-- Prove2me | solution 1 for MMSDelta2.lemma_7_13
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:54:46.845836+00:00
-- url     : https://prove2.me/submissions/1f121301-c54b-4094-a608-37fdc743249e

import Mathlib
import Definitions.hex_bb.hex_a9.Def_MMSDelta2_buildInstance
import Definitions.hex_94.hex_db.Def_MMSDelta2_HasMMSAllocation

open MMSDelta2 MMSDelta2.FourPartInstance Finset StrategicAlloc

set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

private abbrev Cell := Fin 5 × Fin 5
private abbrev Item (I : FourPartInstance) := Fin (4 * I.q) × Fin I.q
private abbrev Good (I : FourPartInstance) := Fin (numCore + 4 * I.q * I.q)
private abbrev Cut (I : FourPartInstance) := Good I → Fin 5

private lemma inj_core : Function.Injective corePos := by
  intro i j h
  exact (corePosSet.orderIsoOfFin rfl).injective
    (Subtype.ext (finProdFinEquiv.symm.injective h))

private lemma cover_core : univ.image corePos = kpwAplus := by
  ext p
  constructor
  · intro hp
    obtain ⟨k, _, rfl⟩ := mem_image.mp hp
    have hm := (corePosSet.orderIsoOfFin rfl k).property
    obtain ⟨a, ha, he⟩ := mem_map.mp hm
    change finProdFinEquiv a = _ at he
    unfold corePos
    rw [← he, Equiv.symm_apply_apply]
    exact ha
  · intro hp
    let a : corePosSet := ⟨finProdFinEquiv p, mem_map.mpr ⟨p, hp, rfl⟩⟩
    refine mem_image.mpr ⟨(corePosSet.orderIsoOfFin rfl).symm a, mem_univ _, ?_⟩
    unfold corePos
    rw [OrderIso.apply_symm_apply]
    exact finProdFinEquiv.symm_apply_apply p

private instance : Nonempty (Fin numCore) := ⟨⟨0, by decide +kernel⟩⟩

private noncomputable def cg (I : FourPartInstance) (p : Cell) : Good I :=
  finSumFinEquiv (.inl (Function.invFun corePos p))

private def ag (I : FourPartInstance) (p : Item I) : Good I :=
  finSumFinEquiv (.inr (finProdFinEquiv p))

private noncomputable def X (I : FourPartInstance) (f : Cut I) (t : Fin 5) :=
  kpwAplus.filter fun p => f (cg I p) = t

private def Y (I : FourPartInstance) (f : Cut I) (t : Fin 5) :=
  univ.filter fun p => f (ag I p) = t

private def extra (I : FourPartInstance) (z : Fin 5) (S : Finset (Item I)) : ℤ :=
  ∑ p ∈ S, I.asgVal z p.1 p.2

private noncomputable def money (I : FourPartInstance) (z : Fin 5) (f : Cut I) (t : Fin 5) : ℤ :=
  ∑ p ∈ X I f t, I.coreVal z p.1 p.2 + extra I z (Y I f t)

private lemma value (I : FourPartInstance) (z : Fin 5) (f : Cut I) (t : Fin 5) :
    RRFair.val (realVal I.buildInstance) z (univ.filter fun g => f g = t) =
      (money I z f t : ℝ) := by
  let e : Fin numCore ⊕ Fin (4 * I.q * I.q) ≃ Good I := finSumFinEquiv
  unfold RRFair.val money extra X Y
  rw [sum_filter, ← Equiv.sum_comp e, Fintype.sum_sum_type,
    sum_filter, sum_filter, ← cover_core, sum_image inj_core.injOn, Int.cast_add]
  congr 1
  · rw [Int.cast_sum]
    apply sum_congr rfl
    intro k _
    simp [e, realVal, buildInstance, goodKind, cg, Function.leftInverse_invFun inj_core k]
  · rw [Int.cast_sum]
    apply Fintype.sum_equiv finProdFinEquiv.symm
    intro k
    unfold ag
    rw [Equiv.apply_symm_apply]
    simp [e, realVal, buildInstance, goodKind]

private def cut (I : FourPartInstance) (u : Cell → Fin 5) (v : Item I → Fin 5) : Cut I :=
  fun g => match I.goodKind g with
  | .inl k => u (corePos k)
  | .inr p => v p

private lemma X_cut (I : FourPartInstance) (u : Cell → Fin 5) (v : Item I → Fin 5) (t : Fin 5) :
    X I (cut I u v) t = kpwAplus.filter (fun p => u p = t) := by
  apply filter_congr
  intro p hp
  rw [← cover_core] at hp
  obtain ⟨k, _, rfl⟩ := mem_image.mp hp
  simp [cut, cg, goodKind, Function.leftInverse_invFun inj_core k]

private lemma Y_cut (I : FourPartInstance) (u : Cell → Fin 5) (v : Item I → Fin 5) (t : Fin 5) :
    Y I (cut I u v) t = univ.filter (fun p => v p = t) := by
  apply filter_congr
  intro p _
  simp [cut, ag, goodKind]

private lemma no_delta (I : FourPartInstance) (z : Fin 5) (p : Cell) (hp : p ∉ kpwAplus) :
    I.delta z p.1 p.2 = 0 := by
  have hb : ∀ i, (i,4) ∈ kpwAplus ∧ (4,i) ∈ kpwAplus := by decide +kernel
  obtain ⟨i,j⟩ := p
  have hi : i ≠ 4 := by rintro rfl; exact hp (hb j).2
  have hj : j ≠ 4 := by rintro rfl; exact hp (hb i).1
  simp [delta, hi, hj]

private lemma row_money (I : FourPartInstance) (z : Fin 5) (f : Cut I) (t i : Fin 5)
    (h : X I f t = rowSet kpwAplus i) :
    money I z f t = I.tau + (∑ j, I.delta z i j) + extra I z (Y I f t) := by
  have hm : ∀ r, ∑ p ∈ rowSet kpwAplus r, kpwA p.1 p.2 = kpwAlpha := by decide +kernel
  have hd : ∑ p ∈ rowSet kpwAplus i, I.delta z p.1 p.2 = ∑ j, I.delta z i j := by
    rw [rowSet, sum_filter, sum_subset (subset_univ _)
      (fun p _ hp => by simp [no_delta I z p hp]), Fintype.sum_prod_type]
    simp [sum_ite_irrel]
  simp only [money, h, coreVal, sum_add_distrib, hd, ← mul_sum, ← Nat.cast_sum, hm, tau]

private lemma col_money (I : FourPartInstance) (z : Fin 5) (f : Cut I) (t i : Fin 5)
    (h : X I f t = colSet kpwAplus i) :
    money I z f t = I.tau + (∑ j, I.delta z j i) + extra I z (Y I f t) := by
  have hm : ∀ r, ∑ p ∈ colSet kpwAplus r, kpwA p.1 p.2 = kpwAlpha := by decide +kernel
  have hd : ∑ p ∈ colSet kpwAplus i, I.delta z p.1 p.2 = ∑ j, I.delta z j i := by
    rw [colSet, sum_filter, sum_subset (subset_univ _)
      (fun p _ hp => by simp [no_delta I z p hp]), Fintype.sum_prod_type]
    simp
  simp only [money, h, coreVal, sum_add_distrib, hd, ← mul_sum, ← Nat.cast_sum, hm, tau]

private def wt (p : Cell) : ℕ := kpwA p.1 p.2

private def cells : List Cell :=
  [(0, 0), (1, 1), (2, 2), (3, 3), (4, 3), (3, 4), (2, 4), (4, 2), (1, 4), (4, 1),
   (4, 4), (0, 4), (4, 0), (3, 2), (2, 3), (2, 1), (1, 2), (1, 0), (0, 1)]

-- Keep the weight of the unused suffix so that impossible branches terminate early.
private def collect : List Cell → ℕ → ℕ → List (Finset Cell)
  | [], _, k => if k = 0 then [∅] else []
  | p :: ps, total, k =>
    if total < k then [] else
      (if wt p ≤ k then
        (collect ps (total - wt p) (k - wt p)).map (insert p)
       else []) ++ collect ps (total - wt p) k

private lemma complete (ps : List Cell) (hd : ps.Nodup) (X : Finset Cell)
    (hx : X ⊆ ps.toFinset) (total k : ℕ)
    (ht : ∑ p ∈ ps.toFinset, wt p = total) (hk : ∑ p ∈ X, wt p = k) :
    X ∈ collect ps total k := by
  induction ps generalizing X total k with
  | nil =>
    simp at hx
    subst X
    simp at hk
    simp [collect, ← hk]
  | cons p ps ih =>
    have hle : k ≤ total := by rw [← ht, ← hk]; exact sum_le_sum_of_subset hx
    obtain ⟨hp, hps⟩ := List.nodup_cons.mp hd
    rw [List.toFinset_cons, sum_insert (by simpa using hp)] at ht
    have ht' : ∑ a ∈ ps.toFinset, wt a = total - wt p := by omega
    rw [collect, if_neg (not_lt.mpr hle), List.mem_append]
    rw [List.toFinset_cons] at hx
    by_cases h : p ∈ X
    · left
      have he := sum_erase_add X wt h
      rw [if_pos (show wt p ≤ k by omega), List.mem_map]
      refine ⟨X.erase p, ih hps _ ?_ _ _ ht' (by omega), insert_erase h⟩
      intro a ha
      exact (mem_insert.mp (hx (mem_erase.mp ha).2)).resolve_left (mem_erase.mp ha).1
    · right
      refine ih hps X ?_ _ _ ht' hk
      intro a ha
      exact (mem_insert.mp (hx ha)).resolve_left (by rintro rfl; exact h ha)

private theorem catalogue (X : Finset Cell) (hx : X ⊆ cells.toFinset)
    (k : ℕ) (hk : ∑ p ∈ X, wt p = k) : X ∈ collect cells (5 * kpwAlpha) k :=
  complete cells (by decide +kernel) X hx _ _ (by decide +kernel) hk

private def bundles : List (Finset Cell) :=
  [{(0, 0), (0, 4), (0, 1)},
    {(0, 0), (4, 0), (1, 0)},
    {(1, 1), (1, 4), (1, 2), (1, 0)},
    {(1, 1), (4, 1), (2, 1), (0, 1)},
    {(1, 1), (0, 4), (4, 0), (1, 0), (0, 1)},
    {(2, 2), (2, 4), (2, 3), (2, 1)},
    {(2, 2), (4, 2), (3, 2), (1, 2)},
    {(2, 2), (1, 4), (4, 1), (2, 1), (1, 2), (1, 0), (0, 1)},
    {(3, 3), (4, 3), (2, 3)},
    {(3, 3), (3, 4), (3, 2)},
    {(3, 3), (2, 4), (4, 2), (3, 2), (2, 3), (2, 1), (1, 2)},
    {(4, 3), (3, 4), (3, 2), (2, 3)},
    {(4, 3), (4, 2), (4, 1), (4, 4), (4, 0)},
    {(3, 4), (2, 4), (1, 4), (4, 4), (0, 4)}]

private lemma units : collect cells (5 * kpwAlpha) kpwAlpha = bundles := by
  decide +kernel

private lemma checkBundles (P : Finset Cell → Prop) [DecidablePred P]
    (h : bundles.all (fun B => decide (P B)) = true) : ∀ B ∈ bundles, P B := by
  simpa only [List.all_eq_true, decide_eq_true_eq] using h

private lemma rigid (X : Fin 5 → Finset Cell) (hX : IsPartitionOf cells.toFinset X)
    (hs : ∀ t, X t ∈ bundles) : IsRowOrColPartition cells.toFinset X := by
  -- The corner can only lie in the last row or the last column.
  have corner : ∀ B ∈ bundles, (4,4) ∈ B →
      B = rowSet cells.toFinset 4 ∨ B = colSet cells.toFinset 4 := by
    apply checkBundles
    decide +kernel
  have row : ∀ B ∈ bundles, Disjoint B (rowSet cells.toFinset 4) →
      ∃ i, B = rowSet cells.toFinset i := by
    apply checkBundles
    decide +kernel
  have col : ∀ B ∈ bundles, Disjoint B (colSet cells.toFinset 4) →
      ∃ i, B = colSet cells.toFinset i := by
    apply checkBundles
    decide +kernel
  have hc : (4,4) ∈ univ.biUnion X := by rw [hX.2]; decide +kernel
  obtain ⟨t, _, ht⟩ := mem_biUnion.mp hc
  have finish (L : Fin 5 → Finset Cell) (hl : ∀ i, (L i).Nonempty)
      (hu : ∀ B ∈ bundles, Disjoint B (L 4) → ∃ i, B = L i) (he : X t = L 4) :
      ∃ π : Equiv.Perm (Fin 5), ∀ i, X i = L (π i) := by
    have covers (i : Fin 5) : ∃ j, X i = L j := by
      by_cases hi : i = t
      · exact ⟨4, hi ▸ he⟩
      · exact hu _ (hs i) (he ▸ hX.1 hi)
    choose f hf using covers
    have inj : Function.Injective f := by
      intro i j hij
      by_contra h
      have hd : Disjoint (X i) (X j) := hX.1 h
      rw [hf i, hf j, hij] at hd
      exact (hl (f j)).ne_empty (disjoint_self.mp hd)
    exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, rfl⟩), hf⟩
  rcases corner _ (hs t) ht with he|he
  · exact Or.inl (finish (rowSet cells.toFinset) (by decide +kernel) row he)
  · exact Or.inr (finish (colSet cells.toFinset) (by decide +kernel) col he)

private lemma support : kpwAplus = cells.toFinset := by decide +kernel

private lemma fullPartition (X : Fin 5 → Finset Cell) (hX : IsPartitionOf kpwAplus X)
    (h : ∀ t, kpwAlpha ≤ ∑ p ∈ X t, wt p) : IsRowOrColPartition kpwAplus X := by
  rw [support] at hX ⊢
  have ht : ∑ t, ∑ p ∈ X t, wt p = 5 * kpwAlpha := by
    have hd : (↑(univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint X :=
      fun _ _ _ _ hne => hX.1 hne
    rw [← sum_biUnion hd, hX.2]
    decide +kernel
  apply rigid _ hX
  intro t
  rw [← units]
  have hsub : X t ⊆ cells.toFinset := by
    rw [← hX.2]
    exact subset_biUnion_of_mem X (mem_univ t)
  apply catalogue _ hsub
  by_contra hne
  have hbad := sum_lt_sum (s := univ) (f := fun _ : Fin 5 => kpwAlpha)
    (g := fun t => ∑ p ∈ X t, wt p) (fun t _ => h t)
    ⟨t, mem_univ t, lt_of_le_of_ne (h t) (Ne.symm hne)⟩
  simp [ht] at hbad

private lemma omegaTotal (I : FourPartInstance) : I.omegaSum univ = I.Wsc := by
  have geom (n : ℕ) : (∑ i : Fin n, 2 ^ i.val : ℕ) + 1 = 2 ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc, pow_succ]
      simp only [Fin.val_last, Fin.val_castSucc]
      omega
  have he : I.omegaSum univ = ∑ i : Fin I.R, 2 ^ i.val := by
    apply Fintype.sum_equiv (finProdFinEquiv.trans Fin.revPerm)
    intro p
    change 2 ^ (I.R - (I.q * p.1.val + p.2.val + 1)) = 2 ^ (finProdFinEquiv p).rev.val
    rw [Fin.val_rev, finProdFinEquiv_apply_val, add_comm (I.q * p.1.val)]
    rfl
  rw [he, Wsc, ← geom]
  omega

private lemma omegaLe (I : FourPartInstance) (S : Finset (Item I)) : I.omegaSum S ≤ I.Wsc := by
  rw [← omegaTotal]
  exact sum_le_sum_of_subset (subset_univ _)

private lemma asg_nonneg (I : FourPartInstance) (z : Fin 5) (p : Item I) :
    0 ≤ I.asgVal z p.1 p.2 := by
  have hD : 0 < I.D := by unfold D; omega
  have hc : 1 ≤ (I.cons p.1 p.2 : ℤ) := by
    have h := Nat.pow_pos (n := p.1.val) hD
    unfold FourPartInstance.cons
    omega
  have hw : I.omega p.1 p.2 ≤ I.Wsc := by simpa [omegaSum] using omegaLe I {p}
  unfold asgVal K pen
  split_ifs <;> first | omega | nlinarith

private lemma extra_le (I : FourPartInstance) (z : Fin 5) (S : Finset (Item I)) :
    extra I z S ≤ I.V z := by
  have he : extra I z univ = I.V z := by simp [extra, V, Fintype.sum_prod_type]
  rw [← he]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun p _ _ => asg_nonneg I z p)

private lemma threshold (I : FourPartInstance) (z : Fin 5) (f : Cut I) (t : Fin 5)
    (h : I.tau ≤ money I z f t) : kpwAlpha ≤ ∑ p ∈ X I f t, wt p := by
  have hb : (∑ p ∈ kpwAplus, |I.delta z p.1 p.2|) + I.V z < I.Gam := by
    unfold Gam
    exact lt_add_of_pos_of_le (by decide : (0 : ℤ) < 1)
      (le_sup' (fun i => (∑ p ∈ kpwAplus, |I.delta i p.1 p.2|) + I.V i) (mem_univ z))
  have hd : (∑ p ∈ X I f t, I.delta z p.1 p.2) ≤ ∑ p ∈ kpwAplus, |I.delta z p.1 p.2| := by
    refine le_trans (sum_le_sum (fun p _ => le_abs_self (I.delta z p.1 p.2))) ?_
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)
  have hv := extra_le I z (Y I f t)
  have hg : 0 < I.Gam := by
    have hn : 0 ≤ extra I z (Y I f t) := sum_nonneg (fun p _ => asg_nonneg I z p)
    have ha : 0 ≤ ∑ p ∈ kpwAplus, |I.delta z p.1 p.2| := sum_nonneg (fun _ _ => abs_nonneg _)
    omega
  by_contra! hl
  have hs : ((∑ p ∈ X I f t, wt p : ℕ) : ℤ) + 1 ≤ kpwAlpha := by omega
  have hm := mul_le_mul_of_nonneg_left hs hg.le
  simp only [money, coreVal, sum_add_distrib, ← mul_sum, ← Nat.cast_sum, tau] at h
  unfold wt at hm
  rw [mul_add, mul_one] at hm
  omega

private lemma core_shape (I : FourPartInstance) (f : Cut I) (z : Fin 5 → Fin 5)
    (h : ∀ t, I.tau ≤ money I (z t) f t) : IsRowOrColPartition kpwAplus (X I f) := by
  apply fullPartition _ _ (fun t => threshold I (z t) f t (h t))
  constructor
  · intro s t hne
    apply disjoint_left.mpr
    intro p hs ht
    exact hne ((mem_filter.mp hs).2.symm.trans (mem_filter.mp ht).2)
  · ext p
    simp [X]

private lemma muLower (I : FourPartInstance) (z : Fin 5) (a : ℤ) (f : Cut I)
    (h : ∀ t, a ≤ money I z f t) : (a : ℝ) ≤ CutChoose.mu (realVal I.buildInstance) z := by
  unfold CutChoose.mu LittleCharity.MMS.mms
  refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove f)
  apply le_ciInf
  intro t
  rw [value]
  exact_mod_cast h t

private def digits {n : ℕ} (D : ℕ) (f : Fin n → ℕ) (a : ℕ) :=
  ∑ i, f i * D ^ i.val + D ^ n * a

private lemma split_digits {n : ℕ} (D : ℕ) (f : Fin (n+1) → ℕ) (a : ℕ) :
    digits D f a = f 0 + D * digits D (fun i : Fin n => f i.succ) a := by
  unfold digits
  rw [Fin.sum_univ_succ, mul_add, mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ',
    mul_left_comm D (f _), mul_assoc, add_assoc]

-- The carry after the block of n digits is unrestricted.
private lemma read_digits {n D : ℕ} {f g : Fin n → ℕ} {a b : ℕ}
    (hf : ∀ i, f i < D) (hg : ∀ i, g i < D) (h : digits D f a = digits D g b) :
    f = g ∧ a = b := by
  induction n with
  | zero => exact ⟨Subsingleton.elim _ _, by simpa [digits] using h⟩
  | succ n ih =>
    rw [split_digits, split_digits D g] at h
    have he := congrArg (· % D) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0), Nat.mod_eq_of_lt (hg 0)] at he
    rw [he] at h
    have htail := Nat.mul_left_cancel (Nat.zero_le _ |>.trans_lt (hf 0)) (Nat.add_left_cancel h)
    obtain ⟨hfg, hab⟩ := ih (fun i => hf i.succ) (fun i => hg i.succ) htail
    refine ⟨?_, hab⟩
    funext i
    exact Fin.cases he (fun j => congrFun hfg j) i

private def timesUsed (I : FourPartInstance) (S : Finset (Item I)) (i : Fin (4 * I.q)) :=
  (univ.filter fun j => (i,j) ∈ S).card

private def loadAt (I : FourPartInstance) (S : Finset (Item I)) (j : Fin I.q) :=
  ∑ i ∈ univ.filter (fun i => (i,j) ∈ S), I.w i

private lemma expand_sum (I : FourPartInstance) (S : Finset (Item I)) (f : Item I → ℕ) :
    ∑ p ∈ S, f p = ∑ i, ∑ j, if (i,j) ∈ S then f (i,j) else 0 := by
  conv_lhs => rw [← univ_inter S, ← sum_ite_mem, Fintype.sum_prod_type]

private lemma unpack (I : FourPartInstance) (S : Finset (Item I)) :
    I.cSum S = digits I.D (timesUsed I S) (digits I.D (loadAt I S) 0) := by
  unfold cSum FourPartInstance.cons digits
  rw [sum_add_distrib, expand_sum I, expand_sum I, mul_zero, add_zero]
  congr 1
  · apply sum_congr rfl
    intro i _
    rw [← sum_filter]
    change (∑ _j ∈ univ.filter (fun j => (i,j) ∈ S), I.D ^ i.val) = _
    rw [sum_const, smul_eq_mul]
    rfl
  · rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro j _
    rw [← sum_filter, loadAt, sum_mul, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [pow_add]
    ring

private lemma size_four (I : FourPartInstance) (S : Finset (Fin (4 * I.q)))
    (h : ∑ i ∈ S, I.w i = I.T) : S.card = 4 := by
  have hT : 0 < I.T := by
    have hq := I.hq
    have := I.hhigh ⟨0, by omega⟩
    omega
  have hn : S.Nonempty := by
    by_contra! he
    simp [he] at h
    omega
  have lo := sum_lt_sum_of_nonempty hn (fun i _ => I.hlow i)
  have hi := sum_lt_sum_of_nonempty hn (fun i _ => I.hhigh i)
  rw [sum_const, smul_eq_mul, ← mul_sum, h] at lo
  rw [sum_const, smul_eq_mul, ← mul_sum, h] at hi
  have h1 := (Nat.mul_lt_mul_right hT).mp lo
  have h2 := (Nat.mul_lt_mul_right hT).mp hi
  omega

private theorem encoding (I : FourPartInstance) (S : Finset (Fin (4 * I.q) × Fin I.q)) :
    (I.cSum S = I.B ↔
      ∃ σ, I.IsSolution σ ∧ S = Finset.univ.filter (fun p => σ p.1 = p.2)) ∧
    (∀ σ, I.IsSolution σ → S = Finset.univ.filter (fun p => σ p.1 = p.2) →
      I.omegaSum S = I.score σ) := by
  have hb : I.B = digits I.D (fun _ : Fin (4*I.q) => 1) (digits I.D (fun _ : Fin I.q => I.T) 0) := by
    simp only [B, digits, one_mul, mul_zero, add_zero, pow_add, mul_sum]
    exact congrArg (_ + ·) (sum_congr rfl (fun j _ => mul_left_comm _ _ _))
  rw [unpack, hb]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro he
    have hq := I.hq
    have hcount (i) : timesUsed I S i < I.D := by
      unfold timesUsed D
      have := card_le_univ (univ.filter (fun j => (i,j) ∈ S))
      rw [Fintype.card_fin] at this
      omega
    have hload (j) : loadAt I S j < I.D := by
      have hm : loadAt I S j ≤ ∑ i, I.w i := sum_le_sum_of_subset (subset_univ _)
      rw [I.hsum] at hm
      unfold D
      omega
    obtain ⟨hc, hl⟩ := read_digits hcount (fun _ => by unfold D; omega) he
    have hT : I.T ≤ I.q * I.T := Nat.le_mul_of_pos_left I.T hq
    have hweights := (read_digits hload (fun _ => by unfold D; omega) hl).1
    have single (i : Fin (4*I.q)) : ∃ j, (univ.filter fun j => (i,j) ∈ S) = {j} :=
      card_eq_one.mp (congrFun hc i)
    choose σ hσ using single
    have mem (i j) : (i,j) ∈ S ↔ σ i = j := by
      have hm := congrArg (fun U : Finset (Fin I.q) => j ∈ U) (hσ i)
      rw [eq_comm]
      simpa using (Iff.of_eq hm)
    refine ⟨σ, ?_, ?_⟩
    · intro j
      have hj := congrFun hweights j
      simp only [loadAt, mem] at hj
      exact ⟨size_four I _ hj, hj⟩
    · ext ⟨i,j⟩
      simp [mem]
  · rintro ⟨σ, hs, rfl⟩
    have hc : timesUsed I (univ.filter fun p => σ p.1 = p.2) = fun _ => 1 := by
      funext i
      apply card_eq_one.mpr
      refine ⟨σ i, ?_⟩
      ext j
      simp [eq_comm]
    have hl : loadAt I (univ.filter fun p => σ p.1 = p.2) = fun _ => I.T := by
      funext j
      simpa [loadAt] using (hs j).2
    rw [hc, hl]
  · rintro σ _ rfl
    simp [omegaSum, score, sum_filter, Fintype.sum_prod_type, mul_ite]

private lemma lexExtra (I : FourPartInstance) (S : Finset (Item I)) :
    extra I 1 S = I.K * (I.cSum S : ℤ) - I.omegaSum S := by
  simp [extra, asgVal, cSum, omegaSum, sum_sub_distrib, mul_sum]

private lemma lexTotal (I : FourPartInstance) :
    extra I 1 univ = I.K * (I.Ctot : ℤ) - I.Wsc := by
  rw [lexExtra, omegaTotal]
  simp [cSum, Ctot, Fintype.sum_prod_type]

private lemma lexCol (I : FourPartInstance) (f : Cut I) (t i : Fin 5)
    (h : X I f t = colSet kpwAplus i) :
    money I 1 f t = I.tau + I.beta i + extra I 1 (Y I f t) := by
  rw [col_money _ _ _ _ _ h]
  have hd : ∑ j, I.delta 1 j i = I.beta i := by
    fin_cases i <;> simp [Fin.sum_univ_succ, delta]
    ring
  rw [hd]

private lemma lexRow (I : FourPartInstance) (f : Cut I) (t i : Fin 5)
    (h : X I f t = rowSet kpwAplus i) (hi : i ≠ 4) :
    money I 1 f t = I.tau + I.gamma i + extra I 1 (Y I f t) := by
  rw [row_money _ _ _ _ _ h]
  simp [delta, hi]

private lemma forcedFirst (I : FourPartInstance) (f : Cut I) (t i : Fin 5)
    (h : X I f t = rowSet kpwAplus i) (hi : i ≠ 4) (hm : I.tau ≤ money I 1 f t) : i = 0 := by
  by_contra hn
  rw [lexRow _ _ _ _ h hi] at hm
  have hg : I.gamma i = -I.U := by fin_cases i <;> first | rfl | contradiction
  rw [hg, U] at hm
  have hv : I.V 1 = I.K * (I.Ctot : ℤ) - I.Wsc := by
    rw [← lexTotal]
    simp [V, extra, Fintype.sum_prod_type]
  have he := extra_le I 1 (Y I f t)
  rw [hv] at he
  unfold F at hm
  omega

private lemma lexComplement (I : FourPartInstance) (S : Finset (Item I)) :
    I.gamma 0 + extra I 1 Sᶜ = I.K * (I.B : ℤ) - I.K * (I.cSum S : ℤ) + I.omegaSum S := by
  have he : extra I 1 S + extra I 1 Sᶜ = extra I 1 univ := sum_add_sum_compl _ _
  rw [lexTotal, lexExtra I S] at he
  change (I.Wsc : ℤ) - I.K * ((I.Ctot : ℤ) - I.B) + _ = _
  linarith

private lemma lexLimit (I : FourPartInstance) (S T : Finset (Item I)) (hd : Disjoint S T)
    (hc : I.B ≤ I.cSum S) (ht : 0 ≤ I.gamma 0 + extra I 1 T) :
    I.cSum S = I.B ∧ I.gamma 0 + extra I 1 T ≤ I.omegaSum S := by
  have he : I.gamma 0 + extra I 1 T ≤ I.gamma 0 + extra I 1 Sᶜ := by
    apply add_le_add_right
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      exact mem_compl.mpr (fun hs => disjoint_left.mp hd hs hp)
    · exact fun p _ _ => asg_nonneg I 1 p
  rw [lexComplement] at he
  have hk : 0 < I.K := by unfold K; omega
  have hw : (I.omegaSum S : ℤ) < I.K := by have := omegaLe I S; unfold K; omega
  have hEq : I.cSum S = I.B := by
    by_contra hne
    have hh := mul_le_mul_of_nonneg_left (show (I.B : ℤ) + 1 ≤ I.cSum S by omega) hk.le
    rw [mul_add, mul_one] at hh
    omega
  rw [hEq] at he
  exact ⟨hEq, by omega⟩

private lemma graph (I : FourPartInstance) (σ : Fin (4 * I.q) → Fin I.q) (hs : I.IsSolution σ) :
    ∃ S : Finset (Item I), I.cSum S = I.B ∧ I.omegaSum S = I.score σ ∧
      S = univ.filter (fun p => σ p.1 = p.2) := by
  let S : Finset (Item I) := univ.filter (fun p => σ p.1 = p.2)
  exact ⟨S, (encoding I S).1.mpr ⟨σ, hs, rfl⟩, (encoding I S).2 σ hs rfl, rfl⟩

private lemma best (I : FourPartInstance) (hI : I.HasSolution) :
    ∃ σ, I.IsSolution σ ∧ I.OPT = I.score σ := by
  classical
  have hn : (univ.filter I.IsSolution).Nonempty := by
    obtain ⟨σ, hs⟩ := hI
    exact ⟨σ, mem_filter.mpr ⟨mem_univ _, hs⟩⟩
  obtain ⟨σ, hs, he⟩ := exists_mem_eq_sup _ hn I.score
  exact ⟨σ, (mem_filter.mp hs).2, he⟩

private lemma score_le (I : FourPartInstance) (σ : Fin (4 * I.q) → Fin I.q) (hs : I.IsSolution σ) :
    I.score σ ≤ I.OPT := by
  classical
  exact le_sup (mem_filter.mpr ⟨mem_univ _, hs⟩)

private lemma lexLower (I : FourPartInstance) (hI : I.HasSolution) :
    (I.tau : ℝ) + (I.OPT : ℝ) ≤ CutChoose.mu (realVal I.buildInstance) 1 := by
  obtain ⟨σ, hs, hopt⟩ := best I hI
  obtain ⟨S, hc, hw, _⟩ := graph I σ hs
  rw [← hopt] at hw
  have hwsc := omegaLe I S
  let f := cut I Prod.snd (fun p => if p ∈ S then 0 else 1)
  have ha : Y I f 0 = S := by rw [Y_cut]; ext p; simp
  have hb : Y I f 1 = Sᶜ := by rw [Y_cut]; ext p; simp
  have hlow (t : Fin 5) : I.tau + (I.OPT : ℤ) ≤ money I 1 f t := by
    rw [lexCol I f t t (X_cut I _ _ _)]
    by_cases h0 : t = 0
    · rw [h0, ha, lexExtra, hc, hw]
      change _ ≤ I.tau + (I.F - I.K * I.B) + _
      unfold F
      omega
    by_cases h1 : t = 1
    · rw [h1, hb]
      have he := lexComplement I S
      rw [hc, hw] at he
      change _ ≤ I.tau + I.gamma 0 + _
      omega
    have he : 0 ≤ extra I 1 (Y I f t) := sum_nonneg (fun p _ => asg_nonneg I 1 p)
    have hf : I.beta t = I.F := by fin_cases t <;> first | rfl | contradiction
    rw [hf, F]
    omega
  simpa using muLower I 1 _ f hlow

private lemma separate (I : FourPartInstance) (f : Cut I) (s t : Fin 5) (hne : s ≠ t) :
    Disjoint (Y I f s) (Y I f t) := by
  apply disjoint_left.mpr
  intro p hs ht
  exact hne ((mem_filter.mp hs).2.symm.trans (mem_filter.mp ht).2)

private lemma lexUpper (I : FourPartInstance) :
    CutChoose.mu (realVal I.buildInstance) 1 ≤ (I.tau : ℝ) + (I.OPT : ℝ) := by
  unfold CutChoose.mu LittleCharity.MMS.mms
  apply ciSup_le
  intro f
  by_contra! he
  have hall (t : Fin 5) : I.tau + (I.OPT : ℤ) < money I 1 f t := by
    have hh := he.trans_le (ciInf_le (Set.finite_range _).bddBelow t)
    rw [value] at hh
    exact_mod_cast hh
  have hv (t : Fin 5) : I.tau ≤ money I 1 f t := by have := hall t; omega
  rcases core_shape I f (fun _ => 1) hv with ⟨π, hr⟩ | ⟨π, hc⟩
  · obtain ⟨t, ht⟩ := π.surjective 1
    have h := hr t
    rw [ht] at h
    exact (by decide : (1 : Fin 5) ≠ 0) (forcedFirst I f t 1 h (by decide) (hv t))
  · obtain ⟨s, hs⟩ := π.surjective 0
    obtain ⟨t, ht⟩ := π.surjective 1
    have hne : s ≠ t := by rintro rfl; rw [hs] at ht; contradiction
    have h0 := hall s
    have h1 := hall t
    rw [lexCol _ _ _ _ (hc s), hs, lexExtra] at h0
    rw [lexCol _ _ _ _ (hc t), ht] at h1
    change _ < I.tau + (I.F - I.K * I.B) + _ at h0
    change _ < I.tau + I.gamma 0 + _ at h1
    have hB : I.B ≤ I.cSum (Y I f s) := by
      by_contra! hl
      have hk : 0 < I.K := by unfold K; omega
      have hf : I.F < I.K := by unfold F K; omega
      have hh := mul_le_mul_of_nonneg_left
        (show (I.cSum (Y I f s) : ℤ) + 1 ≤ I.B by omega) hk.le
      rw [mul_add, mul_one] at hh
      omega
    obtain ⟨hEq, hub⟩ := lexLimit I _ _ (separate I f s t hne) hB (by omega)
    obtain ⟨σ, hsol, hg⟩ := (encoding I _).1.mp hEq
    rw [(encoding I _).2 σ hsol hg] at hub
    have := score_le I σ hsol
    omega

private lemma muBalanced (I : FourPartInstance) (z : Fin 5) (f : Cut I)
    (h : ∀ t, money I z f t = I.tau) :
    CutChoose.mu (realVal I.buildInstance) z = (I.tau : ℝ) := by
  refine le_antisymm ?_ (muLower I z _ f (fun t => (h t).ge))
  let w := realVal I.buildInstance z
  have total : ∑ g, w g = ∑ _ : Fin 5, (I.tau : ℝ) := by
    rw [← sum_fiberwise univ f]
    apply sum_congr rfl
    intro t _
    exact (value I z f t).trans (by rw [h])
  unfold CutChoose.mu LittleCharity.MMS.mms
  apply ciSup_le
  intro g
  by_contra! hb
  have hl (t : Fin 5) : (I.tau : ℝ) < ∑ a ∈ univ.filter (fun a => g a = t), w a :=
    hb.trans_le (ciInf_le (Set.finite_range _).bddBelow t)
  have hlt := sum_lt_sum_of_nonempty univ_nonempty (fun t _ => hl t)
  rw [sum_fiberwise, total] at hlt
  exact lt_irrefl _ hlt

private lemma penalty (I : FourPartInstance) : (I.penSum univ : ℤ) = (I.q : ℤ) - 1 := by
  have hq := I.hq
  let l : Fin (4 * I.q) := ⟨4 * I.q - 1, by omega⟩
  let r : Fin I.q := ⟨I.q - 1, by omega⟩
  have per (i : Fin (4 * I.q)) (j : Fin I.q) :
      I.pen i j = if i = l then (if j ≠ r then 1 else 0) else 0 := by
    simp [pen, Fin.ext_iff, l, r, ite_and]
  unfold penSum
  rw [Fintype.sum_prod_type]
  simp only [per, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, if_true,
    sum_boole, filter_ne', card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
    Nat.cast_id, Nat.cast_sub hq, Nat.cast_one]

private lemma p_extra (I : FourPartInstance) (S : Finset (Item I)) :
    extra I 0 S = (I.cSum S : ℤ) - (I.penSum S : ℤ) := by
  simp [extra, asgVal, cSum, penSum, sum_sub_distrib]

private lemma p_total (I : FourPartInstance) : extra I 0 univ = I.VP := by
  rw [p_extra, penalty]
  simp [VP, cSum, Ctot, Fintype.sum_prod_type]

private lemma otherMu (I : FourPartInstance) :
    CutChoose.mu (realVal I.buildInstance) 0 = (I.tau : ℝ) ∧
    CutChoose.mu (realVal I.buildInstance) 2 = (I.tau : ℝ) ∧
    CutChoose.mu (realVal I.buildInstance) 3 = (I.tau : ℝ) ∧
    CutChoose.mu (realVal I.buildInstance) 4 = (I.tau : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply muBalanced I 0 (cut I Prod.snd (fun _ => 4))
    intro t
    rw [col_money I 0 _ t t (X_cut I _ _ _), Y_cut]
    fin_cases t <;> simp [Fin.sum_univ_succ, delta, p_total, show extra I 0 ∅ = 0 by simp [extra]]
    ring
  · apply muBalanced I 2 (cut I Prod.fst (fun _ => 4))
    intro t
    rw [row_money I 2 _ t t (X_cut I _ _ _)]
    fin_cases t <;> simp [Fin.sum_univ_succ, delta, extra, asgVal]
  · apply muBalanced I 3 (cut I Prod.fst (fun _ => 4))
    intro t
    rw [row_money I 3 _ t t (X_cut I _ _ _)]
    fin_cases t <;> simp [Fin.sum_univ_succ, delta, extra, asgVal]
  · apply muBalanced I 4 (cut I Prod.snd (fun _ => 4))
    intro t
    rw [col_money I 4 _ t t (X_cut I _ _ _)]
    fin_cases t <;> simp [Fin.sum_univ_succ, delta, extra, asgVal]

private lemma rows (I : FourPartInstance) (f : Cut I) (h : ∀ z, I.tau ≤ money I z f z) :
    ∃ π : Equiv.Perm (Fin 5), ∀ t, X I f t = rowSet kpwAplus (π t) := by
  rcases core_shape I f id h with hr | ⟨π, hc⟩
  · exact hr
  have last (z : Fin 5) (hz : z = 2 ∨ z = 3) : π z = 4 := by
    have hm := h z
    rw [col_money _ _ _ _ _ (hc z)] at hm
    by_contra hn
    rcases hz with rfl|rfl <;> simp [delta, extra, asgVal, hn] at hm
  exact False.elim ((by decide : (2 : Fin 5) ≠ 3) (π.injective ((last 2 (.inl rfl)).trans
    (last 3 (.inr rfl)).symm)))

private lemma getCut (I : FourPartInstance) (A : Fin 5 → Finset (Good I))
    (hA : RRFair.IsAllocation A) : ∃ f : Cut I, ∀ z, A z = univ.filter (fun g => f g = z) := by
  have covers (g : Good I) : ∃ z, g ∈ A z := by
    have hg : g ∈ univ.biUnion A := by rw [hA.2]; exact mem_univ _
    obtain ⟨z, _, hz⟩ := mem_biUnion.mp hg
    exact ⟨z, hz⟩
  choose f hf using covers
  refine ⟨f, ?_⟩
  intro z
  ext g
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h
    by_contra hn
    exact disjoint_left.mp (hA.1 hn) (hf g) h
  · rintro rfl
    exact hf g

private lemma mmsLower (I : FourPartInstance) (hI : I.HasSolution) (f : Cut I)
    (h : CutChoose.IsApproxMMS 1 (realVal I.buildInstance)
      (fun t => univ.filter (fun g => f g = t))) :
    (∀ z, I.tau ≤ money I z f z) ∧ I.tau + (I.OPT : ℤ) ≤ money I 1 f 1 := by
  have hm (z : Fin 5) : CutChoose.mu (realVal I.buildInstance) z ≤ (money I z f z : ℝ) := by
    simpa only [one_mul, value] using h z
  obtain ⟨hp, h2, h3, h4⟩ := otherMu I
  have ha : I.tau + (I.OPT : ℤ) ≤ money I 1 f 1 := by
    exact_mod_cast (lexLower I hI).trans (hm 1)
  refine ⟨?_, ha⟩
  intro z
  fin_cases z
  · exact_mod_cast hp.ge.trans (hm 0)
  · change I.tau ≤ money I 1 f 1
    omega
  · exact_mod_cast h2.ge.trans (hm 2)
  · exact_mod_cast h3.ge.trans (hm 3)
  · exact_mod_cast h4.ge.trans (hm 4)

private lemma pinned (I : FourPartInstance) (f : Cut I) (h : ∀ z, I.tau ≤ money I z f z) :
    X I f 4 = rowSet kpwAplus 4 ∧ X I f 1 = rowSet kpwAplus 0 ∧
    ∃ i, i ≠ 4 ∧ X I f 0 = rowSet kpwAplus i ∧ (i = 1 ∨ i = 2 ∨ i = 3) := by
  obtain ⟨π, hr⟩ := rows I f h
  have h4 : π 4 = 4 := by
    by_contra hn
    have hh := h 4
    rw [row_money _ _ _ _ _ (hr 4)] at hh
    simp [delta, hn, extra, asgVal] at hh
  have h1 : π 1 = 0 := forcedFirst I f 1 _ (hr 1)
    (by rw [← h4]; exact π.injective.ne (by decide)) (h 1)
  have hn4 : π 0 ≠ 4 := by rw [← h4]; exact π.injective.ne (by decide)
  have hn0 : π 0 ≠ 0 := (π.injective.ne (by decide : (0 : Fin 5) ≠ 1)).trans_eq h1
  refine ⟨by rw [hr, h4], by rw [hr, h1], π 0, hn4, hr 0, ?_⟩
  omega

private def binary : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 2 ^ bs.length else 0) + binary bs

private lemma binary_bound (l : List Bool) : binary l < 2 ^ l.length := by
  induction l with
  | nil => simp [binary]
  | cons b l ih =>
    rw [binary, List.length_cons, pow_succ]
    split <;> omega

private lemma binary_order (l r : List Bool) (h : l.length = r.length) :
    l < r ↔ binary l < binary r := by
  induction l generalizing r with
  | nil => cases r <;> simp_all [binary]
  | cons a l ih =>
    cases r with
    | nil => simp at h
    | cons b r =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      have hl := binary_bound l
      have hr := binary_bound r
      rw [h] at hl
      cases a <;> cases b
      · simp [binary, ih r h]
      · rw [List.cons_lt_cons_iff]
        exact iff_of_true (.inl Bool.false_lt_true) (by simp [binary]; omega)
      · have hn : ¬ (true < false) := by decide
        simp [List.cons_lt_cons_iff, hn, binary, h]
        omega
      · simp [binary, h, ih r h]

private lemma binary_block {q : ℕ} (b : Fin q → Bool) (l : List Bool) :
    binary ((List.finRange q).map b ++ l) =
      (∑ j : Fin q, 2 ^ (q + l.length - (j.val + 1)) * (if b j then 1 else 0)) + binary l := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [List.finRange_succ, List.map_cons, List.map_map, List.cons_append, binary, ih,
      Fin.sum_univ_succ, List.length_append, List.length_map, List.length_finRange]
    simp only [Fin.val_zero, Fin.val_succ, Function.comp_apply, ← add_assoc]
    congr 1
    · congr 1
      · rw [show q + 1 + l.length - (0 + 1) = q + l.length by omega]
        split <;> simp_all
      · apply sum_congr rfl
        intro i _
        rw [show q + 1 + l.length - (i.val + 1 + 1) = q + l.length - (i.val + 1) by omega]

private lemma binary_table {m q : ℕ} (σ : Fin m → Fin q) :
    let l := (List.finRange m).flatMap fun i => (List.finRange q).map fun j => decide (σ i = j)
    l.length = m * q ∧ binary l = ∑ i, ∑ j : Fin q,
      2 ^ (m * q - (q * i.val + j.val + 1)) * (if σ i = j then 1 else 0) := by
  induction m with
  | zero => simp [binary]
  | succ m ih =>
    dsimp only
    obtain ⟨hl, hv⟩ := ih (fun i => σ i.succ)
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    constructor
    · rw [List.length_append, hl, List.length_map, List.length_finRange, Nat.succ_mul, add_comm]
    rw [binary_block, hl, hv, Fin.sum_univ_succ]
    congr 1
    · simp [Nat.succ_mul, add_comm q (m * q)]
    · apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      simp only [Fin.val_succ, Nat.succ_mul, Nat.mul_succ]
      rw [show m * q + q - (q * i.val + q + j.val + 1) = m * q - (q * i.val + j.val + 1) by omega]

private lemma maximal (I : FourPartInstance) (σ : Fin (4 * I.q) → Fin I.q) (hs : I.IsSolution σ) :
    I.IsLexMaxSolution σ ↔ I.OPT = I.score σ := by
  have order (u v : Fin (4 * I.q) → Fin I.q) : incString u < incString v ↔ I.score u < I.score v := by
    have hu : binary (incString u) = I.score u := (binary_table u).2
    have hv : binary (incString v) = I.score v := (binary_table v).2
    rw [binary_order (incString u) (incString v) ((binary_table u).1.trans (binary_table v).1.symm), hu, hv]
  constructor
  · intro h
    obtain ⟨τ, ht, he⟩ := best I ⟨σ, hs⟩
    exact le_antisymm (he.trans_le (not_lt.mp (fun hl => h.2 τ ht ((order σ τ).mpr hl)))) (score_le I σ hs)
  · intro he
    refine ⟨hs, ?_⟩
    intro τ ht hl
    exact (not_lt.mpr ((score_le I τ ht).trans_eq he)) ((order σ τ).mp hl)

private lemma last_cell {m q : ℕ} (σ : Fin m → Fin q) (i : Fin m) (j : Fin q)
    (hi : i.val = m - 1) (hj : j.val = q - 1) :
    ((List.finRange m).flatMap fun a => (List.finRange q).map fun b => decide (σ a = b)).getLast? =
      some (decide (σ i = j)) := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    cases q with
    | zero => exact Fin.elim0 j
    | succ q =>
      have hi' : i = Fin.last m := Fin.ext (by simpa using hi)
      have hj' : j = Fin.last q := Fin.ext (by simpa using hj)
      rw [hi', hj']
      simp [List.finRange_succ_last, List.flatMap_append, List.getLast?_append]

private lemma last_bit (I : FourPartInstance) (σ : Fin (4 * I.q) → Fin I.q)
    (S : Finset (Item I)) (hs : S = univ.filter fun p => σ p.1 = p.2) :
    I.penSum S = 0 ↔ (incString σ).getLast? = some true := by
  have hq := I.hq
  let i : Fin (4 * I.q) := ⟨4 * I.q - 1, by omega⟩
  let j : Fin I.q := ⟨I.q - 1, by omega⟩
  unfold incString
  rw [last_cell σ i j rfl rfl, Option.some.injEq, decide_eq_true_eq]
  constructor
  · intro h
    by_contra hn
    have hp : (i,σ i) ∈ S := by simp [hs]
    have he : I.pen i (σ i) ≤ I.penSum S :=
      single_le_sum (f := fun p : Item I => I.pen p.1 p.2) (fun _ _ => Nat.zero_le _) hp
    have hne : (σ i).val ≠ I.q - 1 := fun e => hn (Fin.ext e)
    rw [pen, if_pos ⟨rfl, hne⟩, h] at he
    omega
  · intro h
    apply sum_eq_zero
    rintro ⟨a,b⟩ hp
    have hab : σ a = b := (mem_filter.mp (hs ▸ hp : (a,b) ∈ univ.filter fun p => σ p.1 = p.2)).2
    change I.pen a b = 0
    unfold pen
    apply if_neg
    rintro ⟨ha, hb⟩
    have hai : a = i := Fin.ext ha
    rw [hai, h] at hab
    exact hb (congrArg Fin.val hab.symm)

private lemma necessary (I : FourPartInstance) (hI : I.HasSolution)
    (ha : HasMMSAllocation I.buildInstance) : I.LastBitOne := by
  obtain ⟨A, hA, hMMS⟩ := ha
  obtain ⟨f, hf⟩ := getCut I A hA
  rw [funext hf] at hMMS
  obtain ⟨hm, h1⟩ := mmsLower I hI f hMMS
  obtain ⟨_, hr1, i, hi, hr0, _⟩ := pinned I f hm
  have h0 := hm 0
  rw [row_money _ _ _ _ _ hr0, p_extra] at h0
  have hd : ∑ j, I.delta 0 i j = -(I.B : ℤ) := by simp [delta, hi]
  rw [hd] at h0
  rw [lexRow _ _ _ _ hr1 (by decide)] at h1
  have hc : I.B ≤ I.cSum (Y I f 0) := by omega
  obtain ⟨hb, hw⟩ := lexLimit I _ _ (separate I f 0 1 (by decide)) hc (by omega)
  obtain ⟨σ, hs, hg⟩ := (encoding I _).1.mp hb
  rw [(encoding I _).2 σ hs hg] at hw
  have hscore := score_le I σ hs
  exact ⟨σ, (maximal I σ hs).mpr (by omega), (last_bit I σ _ hg).mp (by omega)⟩

private lemma sufficient (I : FourPartInstance) (h : I.LastBitOne) :
    HasMMSAllocation I.buildInstance := by
  obtain ⟨σ, hs, hl⟩ := h
  obtain ⟨S, hc, hw, hg⟩ := graph I σ hs.1
  have hpen := (last_bit I σ S hg).mpr hl
  rw [← (maximal I σ hs.1).mp hs] at hw
  let π := Equiv.swap (0 : Fin 5) 1
  let f := cut I (fun p => π p.1) (fun p => if p ∈ S then 0 else 1)
  have hr (z : Fin 5) : X I f z = rowSet kpwAplus (π z) := by
    rw [X_cut, rowSet]
    apply filter_congr
    intro p _
    exact π.eq_symm_apply.symm
  have ha : Y I f 0 = S := by rw [Y_cut]; ext p; simp
  have hb : Y I f 1 = Sᶜ := by rw [Y_cut]; ext p; simp
  refine ⟨fun z => univ.filter fun g => f g = z, ?_, ?_⟩
  · constructor
    · intro s t hne
      apply disjoint_left.mpr
      intro g hs ht
      exact hne ((mem_filter.mp hs).2.symm.trans (mem_filter.mp ht).2)
    · ext g
      simp
  intro z
  rw [one_mul, value]
  obtain ⟨hp, h2, h3, h4⟩ := otherMu I
  have h0 : I.tau ≤ money I 0 f 0 := by
    rw [row_money _ _ _ _ _ (hr 0), ha, p_extra, hpen, hc]
    simp [π, delta]
  have h1 : I.tau + (I.OPT : ℤ) ≤ money I 1 f 1 := by
    have hm : π 1 = 0 := Equiv.swap_apply_right _ _
    rw [lexRow _ _ _ _ (hr 1) (by rw [hm]; decide), hm, hb]
    have he := lexComplement I S
    rw [hc, hw] at he
    omega
  have hu (t : Fin 5) (ht : t = 2 ∨ t = 3 ∨ t = 4) : I.tau ≤ money I t f t := by
    rw [row_money _ _ _ _ _ (hr t)]
    rcases ht with rfl|rfl|rfl <;> simp [π, Equiv.swap_apply_def, delta, asgVal, extra, Fin.sum_univ_succ]
  fin_cases z
  · exact hp.trans_le (by exact_mod_cast h0)
  · exact (lexUpper I).trans (by exact_mod_cast h1)
  · exact h2.trans_le (by exact_mod_cast hu 2 (.inl rfl))
  · exact h3.trans_le (by exact_mod_cast hu 3 (.inr (.inl rfl)))
  · exact h4.trans_le (by exact_mod_cast hu 4 (.inr (.inr rfl)))

theorem solution (I : FourPartInstance) (hI : I.HasSolution) :
    HasMMSAllocation I.buildInstance ↔ I.LastBitOne :=
  ⟨necessary I hI, sufficient I⟩
