-- Prove2me | Definitions.hex_9b.hex_c2.Def_EvenCycleListing723_RAM_P_InitA
-- name    : EvenCycleListing723_RAM_P_InitA
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T07:37:48.975406+00:00
-- url     : https://prove2.me/theorems/9bc223cd-d353-4216-9e15-7208246e36f9
-- title:
--   Proofs: initialization procedures and root selection
-- statement:
--   Computing $L=\lceil\log_2 n\rceil$ and the family size, the bit table, the adjacency arrays, and the root selection returning the minimum-label vertex of maximum current degree (the mission's `chooseRoot`) when that degree is at least 2.
--
--   **Formalization Note** Supporting module of the formal proof of `EvenCycleListing723.Main.ram_listing`.
-- source:
--   Neha Pant and Virginia Vassilevska Williams, Listing Even Cycles Even Faster, STOC 2027 submission #723, pp.4-8 (Section 3, Lemma 3.1, proof of Theorem 1.1), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/723.pdf; color coding: Alon-Yuster-Zwick JACM 1995

import Definitions.hex_31.hex_9a.Def_EvenCycleListing723_RAM_Help

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace ECL
open Light EvenCycleListing723.Main

/-! ## Generic helpers (prefixed `initA_`) -/

theorem initA_frame0 (x : ℕ) : frame [0] x = 0 := by
  cases x <;> simp [frame]

section initA_helpers
variable {c : Ctx} {P : Program} {d : ℕ}

theorem initA_set {σ : State} {x : ℕ} {e : Expr} {T : ℕ} {Q : State → Prop}
    (hPB : PB c.B σ) (he : e.eclOK = true) (hc : e.eclCLe c.B)
    (hv0 : 0 ≤ e.val σ) (hvB : e.val σ ≤ c.B) (hT : e.cost + 1 ≤ T)
    (hQ : ∀ σ' : State, σ'.mem = σ.mem → σ'.loc x = e.val σ → (∀ y, y ≠ x → σ'.loc y = σ.loc y) →
      PB c.B σ' → Q σ') :
    Ends c.lim P d (.set x e) σ T Q := by
  refine Ends.set' (Expr.safe hPB c.hl e he hc) hT
    (hQ _ rfl (by simp) (fun y hy => by simp [Function.update_of_ne hy]) ?_)
  exact ⟨locs_update hPB.1 x hv0 hvB, hPB.2⟩

theorem initA_store {σ : State} {r : ℕ} (hr : r < 20) {ie e : Expr} {i : ℕ} {T : ℕ}
    {Q : State → Prop}
    (hPB : PB c.B σ) (h0 : σ.mem 0 = c.n) (hie : ie.val σ = i) (hiB : (i : ℤ) ≤ c.B)
    (ha : (A r ie).eclOK = true) (hac : (A r ie).eclCLe c.B)
    (he : e.eclOK = true) (hc : e.eclCLe c.B)
    (hv0 : 0 ≤ e.val σ) (hvB : e.val σ ≤ c.B) (hT : (A r ie).cost + e.cost + 1 ≤ T)
    (hQ : ∀ σ' : State, σ'.loc = σ.loc → σ'.mem = Function.update σ.mem (cell c.n r i) (e.val σ) →
      PB c.B σ' → σ'.mem 0 = c.n → Q σ') :
    Ends c.lim P d (wr r ie e) σ T Q := by
  have haddr := val_A_nat h0 r ie i hie
  unfold wr
  refine Ends.store' (Expr.safe hPB c.hl _ ha hac) (Expr.safe hPB c.hl _ he hc)
    (by rw [haddr]; exact c.addr hr hiB) hT ?_
  rw [haddr, Int.toNat_natCast]
  refine hQ _ rfl rfl ⟨hPB.1, ?_⟩ ?_
  · intro a
    simp only [Function.update_apply]
    split_ifs
    · exact ⟨hv0, hvB⟩
    · exact hPB.2 a
  · have hne : (0 : ℕ) ≠ cell c.n r i := by unfold cell; omega
    show Function.update σ.mem (cell c.n r i) (e.val σ) 0 = c.n
    rw [Function.update_of_ne hne]; exact h0

theorem initA_forL_nil {lim : Limits} {σ : State} {x : ℕ} {lo hi : Expr} {body : Stmt}
    {Q : State → Prop} {T : ℕ}
    (a b : ℕ) (hba : b ≤ a) (hlo : lo.Safe lim σ) (hloval : lo.val σ = a)
    (hhi : hi.Safe lim { σ with loc := Function.update σ.loc x (a : ℤ) })
    (hhival : hi.val { σ with loc := Function.update σ.loc x (a : ℤ) } = b)
    (hQ : Q { σ with loc := Function.update σ.loc x (a : ℤ) })
    (hT : lo.cost + 1 + (hi.cost + 3) ≤ T) :
    Ends lim P d (forL x lo hi body) σ T Q := by
  unfold forL
  refine Ends.seq' (lo.cost + 1) (hi.cost + 3) (Ends.set' hlo le_rfl ?_) hT
  rw [hloval]
  refine ⟨_, _, Exec.whileFalse ⟨trivial, hhi⟩ ?_, ?_, hQ⟩
  · show ¬ (V x).val _ < hi.val _
    rw [hhival]; simp [V]; omega
  · simp [Cond.cost, V, Expr.cost]; omega

end initA_helpers

/-! ## findRoot -/

section initA_findRoot
variable {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))

theorem initA_chooseRoot_spec (h : Fin n) (hc : chooseRoot G A = some h) :
    h ∈ A ∧ ∀ v ∈ A, (neighbors G A v).card < (neighbors G A h).card ∨
      ((neighbors G A h).card = (neighbors G A v).card ∧ h ≤ v) := by
  unfold chooseRoot at hc
  set d : Fin n → ℕ := fun x => (neighbors G A x).card with hd
  set r : Fin n → Fin n → Bool := fun u v =>
    if (neighbors G A u).card = (neighbors G A v).card then decide (u ≤ v)
    else decide ((neighbors G A v).card ≤ (neighbors G A u).card) with hr
  have hr' : ∀ a b, r a b = true ↔ (d b < d a ∨ (d a = d b ∧ a ≤ b)) := by
    intro a b
    simp only [hr, hd]
    split_ifs with h1
    · simp only [decide_eq_true_eq]; omega
    · simp only [decide_eq_true_eq]; omega
  have htrans : ∀ a b c, r a b = true → r b c = true → r a c = true := by
    intro a b c h1 h2
    rw [hr'] at h1 h2 ⊢
    rw [Fin.le_def] at *
    omega
  have htot : ∀ a b, (r a b || r b a) = true := by
    intro a b
    rw [Bool.or_eq_true, hr', hr']
    rw [Fin.le_def, Fin.le_def]
    omega
  have hsorted := List.pairwise_mergeSort htrans htot A.toList
  obtain ⟨t, ht⟩ := List.head?_eq_some_iff.mp hc
  have hmem : ∀ x, x ∈ A ↔ x ∈ h :: t := by
    intro x
    rw [← ht, List.mem_mergeSort, Finset.mem_toList]
  refine ⟨(hmem h).2 (List.mem_cons_self), ?_⟩
  intro v hv
  rcases List.mem_cons.mp ((hmem v).1 hv) with rfl | hvt
  · exact Or.inr ⟨rfl, le_rfl⟩
  · rw [ht] at hsorted
    have := (List.pairwise_cons.mp hsorted).1 v hvt
    rw [hr'] at this
    exact this

theorem initA_chooseRoot_none (hc : chooseRoot G A = none) : A = ∅ := by
  unfold chooseRoot at hc
  rw [List.head?_eq_none_iff] at hc
  have hp := List.mergeSort_perm A.toList (fun u v =>
    if (neighbors G A u).card = (neighbors G A v).card then decide (u ≤ v)
    else decide ((neighbors G A v).card ≤ (neighbors G A u).card))
  rw [hc] at hp
  have := hp.symm.eq_nil
  exact Finset.toList_eq_nil.mp this

theorem initA_rootVal_low (h : ∀ v ∈ A, (neighbors G A v).card ≤ 1) : rootVal G A = n := by
  unfold rootVal
  rcases hc : chooseRoot G A with _ | u
  · rfl
  · have := h u (initA_chooseRoot_spec G A u hc).1
    simp only
    rw [if_neg (by omega)]

theorem initA_rootVal_high (u : Fin n) (huA : u ∈ A) (h2 : 2 ≤ (neighbors G A u).card)
    (hmax : ∀ v ∈ A, (neighbors G A v).card ≤ (neighbors G A u).card)
    (hfirst : ∀ v ∈ A, v < u → (neighbors G A v).card < (neighbors G A u).card) :
    rootVal G A = u.val := by
  unfold rootVal
  rcases hc : chooseRoot G A with _ | h
  · rw [initA_chooseRoot_none G A hc] at huA; simp at huA
  · obtain ⟨hA, hh⟩ := initA_chooseRoot_spec G A h hc
    have e1 := hh u huA
    have e2 := hmax h hA
    have hhu : h = u := by
      rcases e1 with e1 | ⟨e1, e3⟩
      · omega
      · rcases lt_or_eq_of_le e3 with e3 | e3
        · have := hfirst h hA e3; omega
        · exact e3
    subst hhu
    simp only
    rw [if_pos h2]

end initA_findRoot

/-- The stored length of an alive vertex is its degree. -/
theorem initA_len_eq {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (m : ℕ → ℤ)
    (hadj : AdjOK G m A) (v : Fin n) (hv : v ∈ A) : ar n m 2 v = (neighbors G A v).card := by
  obtain ⟨_, h⟩ := hadj v
  obtain ⟨h0, hnd, hmem, hrng, _⟩ := h hv
  have hfs : (adjList n m v).toFinset = (neighbors G A v).image (fun w => ((w.val : ℕ) : ℤ)) := by
    ext z
    simp only [List.mem_toFinset, Finset.mem_image]
    constructor
    · intro hz
      obtain ⟨hz0, hzn⟩ := hrng z hz
      refine ⟨⟨z.toNat, by omega⟩, ?_, by simp; omega⟩
      rw [← hmem]; simp only; rwa [Int.toNat_of_nonneg hz0]
    · rintro ⟨w, hw, rfl⟩
      exact (hmem w).2 hw
  have hlen : (adjList n m v).length = (neighbors G A v).card := by
    rw [← List.toFinset_card_of_nodup hnd, hfs, Finset.card_image_of_injective]
    intro a b hab
    simp only [Nat.cast_inj] at hab
    exact Fin.ext hab
  have : (adjList n m v).length = (ar n m 2 v).toNat := by simp [adjList]
  omega

theorem findRoot_ok (c : Ctx) (G : SimpleGraph (Fin c.n)) (A : Finset (Fin c.n)) :
    S_findRoot c G A := by
  intro _ d m _ hstd hadj
  have hB0 := c.B_nonneg
  have hnB := c.n_le
  have hB100 := c.B_ge
  set dg : Fin c.n → ℕ := fun v => (neighbors G A v).card with hdg
  have hdgB : ∀ v : Fin c.n, v ∈ A → (dg v : ℤ) ≤ c.B := by
    intro v hv
    have := initA_len_eq G A m hadj v hv
    rw [hdg]; simp only; rw [← this]; exact (hstd.1 _).2
  show Ends _ _ _ _ _ (K * (c.n + 1)) _
  unfold findRootB
  let I : ℕ → State → Prop := fun j σ =>
    σ.loc 2 = j ∧ PB c.B σ ∧ σ.mem = m ∧
      ((σ.loc 0 = c.n ∧ σ.loc 1 = 1 ∧ ∀ v : Fin c.n, v ∈ A → v.val < j → dg v ≤ 1) ∨
       (∃ u : Fin c.n, u ∈ A ∧ u.val < j ∧ σ.loc 0 = u.val ∧ σ.loc 1 = dg u ∧ 2 ≤ dg u ∧
         (∀ v : Fin c.n, v ∈ A → v.val < j → dg v ≤ dg u) ∧
         ∀ v : Fin c.n, v ∈ A → v < u → dg v < dg u))
  have hPB0 : PB c.B ⟨frame [0], m⟩ := ⟨fun x => by simp [initA_frame0, hB0], hstd.1⟩
  refine Ends.seq' 10 (K * (c.n + 1) - 10) ?_ (by simp only [K]; omega)
  refine initA_set hPB0 rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) (by simp [nE, hstd.2]) (by simp [nE, hstd.2]; omega)
    (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_
  intro σ1 hm1 hl1 hlo1 hPB1
  refine Ends.seq' 10 (K * (c.n + 1) - 20) ?_ (by simp only [K]; omega)
  refine initA_set hPB1 rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) (by simp) (by simp; omega) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_
  intro σ2 hm2 hl2 hlo2 hPB2
  have h20 : σ2.loc 0 = c.n := by rw [hlo2 0 (by omega), hl1]; simp [nE, hstd.2]
  have h21 : σ2.loc 1 = 1 := by rw [hl2]; simp
  have hm2' : σ2.mem = m := by rw [hm2, hm1]
  refine Ends.forL' 0 c.n (Nat.zero_le _) I (fun _ => 200)
    (Expr.safe hPB2 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by simp) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨by simp, ⟨locs_update hPB2.1 2 le_rfl hB0, hPB2.2⟩, hm2', Or.inl ⟨?_, ?_, ?_⟩⟩
    · simp [Function.update_of_ne, h20]
    · simp [Function.update_of_ne, h21]
    · intro v _ hv; omega
  · intro j σ _ _ hI
    refine ⟨hI.1, Expr.safe hI.2.1 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))), ?_⟩
    simp [nE, hI.2.2.1, hstd.2]
  · intro j σ _ hj _
    exact c.small_word (by push_cast; omega)
  · intro j σ _ hj hI
    obtain ⟨hx, hPB, hm, hinv⟩ := hI
    have h0 : σ.mem 0 = c.n := by rw [hm]; exact hstd.2
    set v : Fin c.n := ⟨j, hj⟩ with hv
    have hal : (rdE 3 (V 2)).val σ = if v ∈ A then 1 else 0 := by
      rw [val_rdE h0 3 (V 2) j (by simp [hx]), arr_eq_ar, hm]
      exact (hadj v).1
    -- the update of the loop counter preserves everything but loc 2
    have hfin : ∀ σ'' : State, σ''.loc 2 = j → PB c.B σ'' → σ''.mem = m →
        ((σ''.loc 0 = c.n ∧ σ''.loc 1 = 1 ∧ ∀ w : Fin c.n, w ∈ A → w.val < j + 1 → dg w ≤ 1) ∨
         (∃ u : Fin c.n, u ∈ A ∧ u.val < j + 1 ∧ σ''.loc 0 = u.val ∧ σ''.loc 1 = dg u ∧ 2 ≤ dg u ∧
           (∀ w : Fin c.n, w ∈ A → w.val < j + 1 → dg w ≤ dg u) ∧
           ∀ w : Fin c.n, w ∈ A → w < u → dg w < dg u)) →
        σ''.loc 2 = j ∧ I (j + 1) { σ'' with loc := Function.update σ''.loc 2 ((j : ℤ) + 1) } := by
      intro σ'' h2 hPB'' hm'' hinv''
      refine ⟨h2, by simp, ⟨locs_update hPB''.1 2 (by positivity) (by push_cast; omega), hPB''.2⟩,
        hm'', ?_⟩
      simpa [Function.update_of_ne] using hinv''
    -- old bound on dg
    have hbd : 1 ≤ σ.loc 1 ∧ ∀ w : Fin c.n, w ∈ A → w.val < j → (dg w : ℤ) ≤ σ.loc 1 := by
      rcases hinv with ⟨_, h1, hw⟩ | ⟨u, _, _, _, h1, h2u, hw, _⟩
      · exact ⟨by omega, fun w hw' hwj => by rw [h1]; exact_mod_cast hw w hw' hwj⟩
      · exact ⟨by rw [h1]; push_cast; omega, fun w hw' hwj => by rw [h1]; exact_mod_cast hw w hw' hwj⟩
    refine Ends.ite' 180 ⟨Expr.safe hPB c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))), Expr.safe hPB c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))⟩
      ?_ ?_ (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega))
    · intro hc
      simp only [Cond.Holds, hal] at hc
      have hvA : v ∈ A := by by_contra hn; simp [hn] at hc
      have hlen : (rdE 2 (V 2)).val σ = dg v := by
        rw [val_rdE h0 2 (V 2) j (by simp [hx]), arr_eq_ar, hm]
        exact initA_len_eq G A m hadj v hvA
      refine Ends.ite' 150 ⟨trivial, Expr.safe hPB c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))⟩ ?_ ?_ (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega))
      · intro hc2
        simp only [Cond.Holds, hlen, val_V] at hc2
        refine Ends.seq' 10 100 ?_ (by omega)
        refine initA_set hPB rfl trivial (by simp only [val_V, hx]; try positivity)
          (by simp only [val_V, hx]; omega) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_
        intro σa hma hla hloa hPBa
        refine initA_set hPBa rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) ?_ ?_ (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_
        · rw [show (rdE 2 (V 2)).val σa = (rdE 2 (V 2)).val σ by
            simp only [rdE, Expr.val, ECL.A, addE, mulE, C, nE, V, hma, hloa 2 (by omega)]]
          rw [hlen]; positivity
        · rw [show (rdE 2 (V 2)).val σa = (rdE 2 (V 2)).val σ by
            simp only [rdE, Expr.val, ECL.A, addE, mulE, C, nE, V, hma, hloa 2 (by omega)]]
          rw [hlen]; exact hdgB v hvA
        intro σb hmb hlb hlob hPBb
        have hlen' : (rdE 2 (V 2)).val σa = dg v := by
          rw [← hlen]
          simp only [rdE, Expr.val, ECL.A, addE, mulE, C, nE, V, hma, hloa 2 (by omega)]
        refine hfin σb (by rw [hlob 2 (by omega), hloa 2 (by omega), hx]) hPBb
          (by rw [hmb, hma, hm]) (Or.inr ⟨v, hvA, by simp [hv], ?_, ?_, ?_, ?_, ?_⟩)
        · rw [hlob 0 (by omega), hla]; simp [hx, hv]
        · rw [hlb, hlen']
        · have := hbd.1; omega
        · intro w hwA hwj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hwj with hwj | hwj
          · have := hbd.2 w hwA hwj; omega
          · have : w = v := Fin.ext (by simp [hv, hwj])
            rw [this]
        · intro w hwA hwv
          have := hbd.2 w hwA (by simpa [hv, Fin.lt_def] using hwv); omega
      · intro hc2
        simp only [Cond.Holds, hlen, val_V, not_lt] at hc2
        refine Ends.skip' (hfin σ hx hPB hm ?_)
        rcases hinv with ⟨h0', h1, hw⟩ | ⟨u, huA, huj, h0', h1, h2u, hw, hf⟩
        · refine Or.inl ⟨h0', h1, fun w hwA hwj => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hwj with hwj | hwj
          · exact hw w hwA hwj
          · have : w = v := Fin.ext (by simp [hv, hwj])
            rw [this]; rw [h1] at hc2; exact_mod_cast hc2
        · refine Or.inr ⟨u, huA, by omega, h0', h1, h2u, fun w hwA hwj => ?_, hf⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hwj with hwj | hwj
          · exact hw w hwA hwj
          · have : w = v := Fin.ext (by simp [hv, hwj])
            rw [this]; rw [h1] at hc2; exact_mod_cast hc2
    · intro hc
      simp only [Cond.Holds, hal] at hc
      have hvA : v ∉ A := by intro h; simp [h] at hc
      refine Ends.skip' (hfin σ hx hPB hm ?_)
      have hext : ∀ w : Fin c.n, w ∈ A → w.val < j + 1 → w.val < j := by
        intro w hwA hwj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hwj with hwj | hwj
        · exact hwj
        · exfalso; have : w = v := Fin.ext (by simp [hv, hwj])
          exact hvA (this ▸ hwA)
      rcases hinv with ⟨h0', h1, hw⟩ | ⟨u, huA, huj, h0', h1, h2u, hw, hf⟩
      · exact Or.inl ⟨h0', h1, fun w hwA hwj => hw w hwA (hext w hwA hwj)⟩
      · exact Or.inr ⟨u, huA, by omega, h0', h1, h2u, fun w hwA hwj => hw w hwA (hext w hwA hwj), hf⟩
  · intro σ hI
    obtain ⟨_, hPB, hm, hinv⟩ := hI
    refine ⟨⟨hPB.2, by rw [hm]; exact hstd.2⟩, (hPB.1 0).1, (hPB.1 0).2, hm, ?_⟩
    rcases hinv with ⟨h0', _, hw⟩ | ⟨u, huA, _, h0', _, h2u, hw, hf⟩
    · rw [h0', initA_rootVal_low G A (fun v hv => hw v hv v.isLt)]
    · rw [h0', initA_rootVal_high G A u huA h2u (fun v hv => hw v hv v.isLt) hf]
  · simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, K, nE, C, Expr.cost, Nat.sub_zero]
    omega


/-! ## initAdj -/

/-- The neighbours `w' < w` of `v` according to the input matrix of `m`, in increasing order. -/
def initA_lst (n : ℕ) (m : ℕ → ℤ) (v w : ℕ) : List ℕ :=
  (List.range w).filter (fun w' => decide (m (1 + v * n + w') = 1))

theorem initA_lst_succ (n : ℕ) (m : ℕ → ℤ) (v w : ℕ) :
    initA_lst n m v (w + 1) =
      initA_lst n m v w ++ (if m (1 + v * n + w) = 1 then [w] else []) := by
  unfold initA_lst
  rw [List.range_succ, List.filter_append]
  congr 1
  by_cases h : m (1 + v * n + w) = 1 <;> simp [h]

theorem initA_lst_len_le (n : ℕ) (m : ℕ → ℤ) (v w : ℕ) : (initA_lst n m v w).length ≤ w := by
  unfold initA_lst
  exact (List.length_filter_le _ _).trans (by simp)

theorem initA_lst_prefix (n : ℕ) (m : ℕ → ℤ) (v w : ℕ) :
    ∀ k, initA_lst n m v w <+: initA_lst n m v (w + k)
  | 0 => List.prefix_refl _
  | k + 1 => by
      rw [← Nat.add_assoc, initA_lst_succ]
      exact (initA_lst_prefix n m v w k).trans (List.prefix_append _ _)

theorem initA_lst_mem (n : ℕ) (m : ℕ → ℤ) (v w x : ℕ) :
    x ∈ initA_lst n m v w ↔ x < w ∧ m (1 + v * n + x) = 1 := by
  unfold initA_lst; simp

theorem initA_lst_nodup (n : ℕ) (m : ℕ → ℤ) (v w : ℕ) : (initA_lst n m v w).Nodup := by
  unfold initA_lst; exact (List.nodup_range).filter _

theorem initA_lst_getD_len (n : ℕ) (m : ℕ → ℤ) (v w N : ℕ) (hw : w < N) (he : m (1 + v * n + w) = 1) :
    (initA_lst n m v w).length < (initA_lst n m v N).length ∧
      (initA_lst n m v N).getD (initA_lst n m v w).length 0 = w := by
  have hp := initA_lst_prefix n m v (w + 1) (N - (w + 1))
  rw [show w + 1 + (N - (w + 1)) = N by omega, initA_lst_succ, if_pos he] at hp
  have hl := hp.length_le
  simp only [List.length_append, List.length_singleton] at hl
  refine ⟨by omega, ?_⟩
  rw [List.getD_eq_getElem _ _ (by omega)]
  rw [← hp.getElem (by simp)]
  simp

/-- Rows `v < j` are complete. -/
def initA_Rows (n : ℕ) (m m' : ℕ → ℤ) (j : ℕ) : Prop :=
  ∀ v < j, ar n m' 3 v = 1 ∧ ar n m' 2 v = (initA_lst n m v n).length ∧
    (∀ i < (initA_lst n m v n).length, ar n m' 0 (v * n + i) = (initA_lst n m v n).getD i 0) ∧
    ∀ w < n, m (1 + v * n + w) = 1 → ar n m' 1 (v * n + w) = (initA_lst n m v w).length

/-- Row `j` is filled up to column `w`. -/
def initA_Row (n : ℕ) (m m' : ℕ → ℤ) (j w : ℕ) : Prop :=
  ar n m' 3 j = 1 ∧
    (∀ i < (initA_lst n m j w).length, ar n m' 0 (j * n + i) = (initA_lst n m j w).getD i 0) ∧
    ∀ w' < w, m (1 + j * n + w') = 1 → ar n m' 1 (j * n + w') = (initA_lst n m j w').length

theorem initA_Rows_mono {n : ℕ} {m m' m'' : ℕ → ℤ} {j : ℕ} (h : initA_Rows n m m' j)
    (h23 : ∀ i < j, ar n m'' 3 i = ar n m' 3 i ∧ ar n m'' 2 i = ar n m' 2 i)
    (h01 : ∀ i < j * n, ar n m'' 0 i = ar n m' 0 i ∧ ar n m'' 1 i = ar n m' 1 i) :
    initA_Rows n m m'' j := by
  intro v hv
  obtain ⟨a3, a2, a0, a1⟩ := h v hv
  have hvn : ∀ i < n, v * n + i < j * n := by
    intro i hi
    have : (v + 1) * n ≤ j * n := Nat.mul_le_mul_right n hv
    rw [Nat.add_mul] at this; omega
  have hlen := initA_lst_len_le n m v n
  refine ⟨by rw [(h23 v hv).1, a3], by rw [(h23 v hv).2, a2], fun i hi => ?_, fun w hw he => ?_⟩
  · rw [(h01 _ (hvn i (by omega))).1, a0 i hi]
  · rw [(h01 _ (hvn w hw)).2, a1 w hw he]

theorem initA_adjOK {n : ℕ} (G : SimpleGraph (Fin n)) (m m' : ℕ → ℤ) (hinp : InputOK G m)
    (h : initA_Rows n m m' n) : AdjOK G m' Finset.univ := by
  have hE : ∀ v w : Fin n, m (1 + v.val * n + w.val) = 1 ↔ G.Adj v w := by
    intro v w
    have := hinp v w
    rw [this]; split_ifs with h <;> simp [h]
  intro v
  obtain ⟨a3, a2, a0, a1⟩ := h v v.isLt
  have hadjL : adjList n m' v = (initA_lst n m v n).map (fun x : ℕ => (x : ℤ)) := by
    apply List.ext_getElem
    · simp [adjList, a2]
    · intro i h1 h2
      simp only [adjList, List.getElem_map, List.getElem_range]
      simp only [List.length_map] at h2
      rw [a0 i h2, List.getD_eq_getElem _ _ h2]
  refine ⟨by simp [a3], fun _ => ⟨by rw [a2]; positivity, ?_, ?_, ?_, ?_⟩⟩
  · rw [hadjL]; exact (initA_lst_nodup n m v n).map (fun a b h => by exact_mod_cast h)
  · intro w
    rw [hadjL, List.mem_map]
    simp only [Nat.cast_inj, exists_eq_right, initA_lst_mem]
    simp only [neighbors, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hE]; simp [w.isLt]
  · intro x hx
    rw [hadjL, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [initA_lst_mem] at hy
    exact ⟨by positivity, by exact_mod_cast hy.1⟩
  · intro w hw
    have hw' : m (1 + v.val * n + w.val) = 1 := by
      rw [hE]; simpa [neighbors] using hw
    obtain ⟨hl, hg⟩ := initA_lst_getD_len n m v w n w.isLt hw'
    rw [a1 w w.isLt hw', a2, Int.toNat_natCast, a0 _ hl, hg]
    exact ⟨by positivity, by exact_mod_cast hl, rfl⟩

/-- Outer-loop invariant of initAdj. -/
def initA_adjI (c : Ctx) (m : ℕ → ℤ) (j : ℕ) (σ : State) : Prop :=
  σ.loc 1 = j ∧ PB c.B σ ∧ σ.mem 0 = c.n ∧ Same c.n [0, 1, 2, 3] m σ.mem ∧ initA_Rows c.n m σ.mem j

/-- Inner-loop invariant of initAdj. -/
def initA_adjJ (c : Ctx) (m : ℕ → ℤ) (j w : ℕ) (σ : State) : Prop :=
  σ.loc 1 = j ∧ σ.loc 2 = w ∧ σ.loc 3 = (initA_lst c.n m j w).length ∧ PB c.B σ ∧
    σ.mem 0 = c.n ∧ Same c.n [0, 1, 2, 3] m σ.mem ∧ initA_Rows c.n m σ.mem j ∧
    initA_Row c.n m σ.mem j w

theorem initA_adj_inner (c : Ctx) (m : ℕ → ℤ) {P : Program} {d : ℕ} (j : ℕ) (hj : j < c.n)
    (w : ℕ) (hw : w < c.n) (σ : State) (hJ : initA_adjJ c m j w σ) :
    Ends c.lim P d
      (.ite (adjE (V 1) (V 2) =' C 1)
        (wr 0 (V 1 *' nE +' V 3) (V 2) ;; wr 1 (V 1 *' nE +' V 2) (V 3) ;; .set 3 (V 3 +' C 1))
        .skip) σ 200
      (fun σ'' => σ''.loc 2 = w ∧
        initA_adjJ c m j (w + 1) { σ'' with loc := Function.update σ''.loc 2 ((w : ℤ) + 1) }) := by
  obtain ⟨h1, h2, h3, hPB, h0, hS, hRs, hR3, hR0, hR1⟩ := hJ
  have hB0 := c.B_nonneg
  have hnn := c.nn_le
  have hnB := c.n_le
  set l := (initA_lst c.n m j w).length with hl
  have hlw : l ≤ w := initA_lst_len_le c.n m j w
  have hjn : (j + 1) * c.n ≤ c.n * c.n := Nat.mul_le_mul_right c.n hj
  have hjn' : j * c.n + c.n ≤ c.n * c.n := by rw [Nat.add_mul] at hjn; omega
  have hjnB : ((j * c.n + c.n : ℕ) : ℤ) ≤ c.B := by
    have : ((j * c.n + c.n : ℕ) : ℤ) ≤ (c.n * c.n : ℕ) := by exact_mod_cast hjn'
    push_cast at this ⊢; omega
  have hval : (adjE (V 1) (V 2)).val σ = m (1 + j * c.n + w) := by
    rw [val_adjE h0 (V 1) (V 2) j w (by simp [h1]) (by simp [h2])]
    exact hS.1 _ (by nlinarith)
  -- finishing: bumping loc 2
  have hfin : ∀ σ'' : State, σ''.loc 1 = j → σ''.loc 2 = w →
      σ''.loc 3 = (initA_lst c.n m j (w + 1)).length → PB c.B σ'' → σ''.mem 0 = c.n →
      Same c.n [0, 1, 2, 3] m σ''.mem → initA_Rows c.n m σ''.mem j →
      initA_Row c.n m σ''.mem j (w + 1) →
      σ''.loc 2 = w ∧
        initA_adjJ c m j (w + 1) { σ'' with loc := Function.update σ''.loc 2 ((w : ℤ) + 1) } := by
    intro σ'' a1 a2 a3 a4 a5 a6 a7 a8
    refine ⟨a2, by simp [Function.update_of_ne, a1], by simp, by simp [Function.update_of_ne, a3],
      ⟨locs_update a4.1 2 (by positivity) (by push_cast; omega), a4.2⟩, a5, a6, a7, a8⟩
  refine Ends.ite' 180 ⟨Expr.safe hPB c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))), Expr.safe hPB c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))⟩
    ?_ ?_ (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega))
  · intro hc
    simp only [Cond.Holds, hval, val_C] at hc
    have he : m (1 + j * c.n + w) = 1 := by exact_mod_cast hc
    have hsucc : initA_lst c.n m j (w + 1) = initA_lst c.n m j w ++ [w] := by
      rw [initA_lst_succ, if_pos he]
    refine Ends.seq' 40 140 ?_ (by omega)
    refine initA_store (i := j * c.n + l) (by norm_num) hPB h0 (by simp [h1, h0, h3]; try ring)
      (by push_cast at hjnB ⊢; omega) rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) rfl trivial (by simp [h2])
      (by simp [h2]; omega) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_
    intro σa hla hma hPBa h0a
    refine Ends.seq' 40 100 ?_ (by omega)
    have hla' : ∀ x, σa.loc x = σ.loc x := fun x => by rw [hla]
    refine initA_store (i := j * c.n + w) (by norm_num) hPBa h0a (by simp [hla', h1, h0a, h2])
      (by push_cast at hjnB ⊢; omega) rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) rfl trivial (by simp [hla', h3])
      (by simp [hla', h3]; omega) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_
    intro σb hlb hmb hPBb h0b
    have hlb' : ∀ x, σb.loc x = σ.loc x := fun x => by rw [hlb, hla]
    refine initA_set hPBb rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) (by simp [hlb', h3]; positivity) (by simp [hlb', h3]; omega)
      (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_
    intro σc hmc hlc hloc hPBc
    have hmem : σc.mem = Function.update (Function.update σ.mem (cell c.n 0 (j * c.n + l)) (w : ℤ))
        (cell c.n 1 (j * c.n + w)) (l : ℤ) := by
      rw [hmc, hmb, hma]; simp [hla', h2, hlb', h3]
    have ar_c : ∀ r i, ar c.n σc.mem r i = ar c.n (Function.update (Function.update σ.mem
        (cell c.n 0 (j * c.n + l)) (w : ℤ)) (cell c.n 1 (j * c.n + w)) (l : ℤ)) r i := by
      intro r i; rw [hmem]
    have hSc : Same c.n [0, 1, 2, 3] m σc.mem := by
      rw [hmem]
      exact (hS.trans (Same.store (by simp) (by norm_num) _ _)).trans
        (Same.store (by simp) (by norm_num) _ _)
    refine hfin σc (by rw [hloc 1 (by omega), hlb', h1]) (by rw [hloc 2 (by omega), hlb', h2])
      (by rw [hlc, hsucc]; simp [hlb', h3]; exact hl) hPBc (by rw [hmc, h0b])
      hSc ?_ ?_
    · refine initA_Rows_mono hRs (fun i hi => ?_) (fun i hi => ?_)
      · rw [ar_c, ar_update_ne (by norm_num) (by norm_num) _ _ (by omega),
          ar_update_ne (by norm_num) (by norm_num) _ _ (by omega),
          ar_c, ar_update_ne (by norm_num) (by norm_num) _ _ (by omega),
          ar_update_ne (by norm_num) (by norm_num) _ _ (by omega)]
        exact ⟨rfl, rfl⟩
      · rw [ar_c, ar_update_ne (by norm_num) (by norm_num) _ _ (by omega),
          ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inr (by omega)),
          ar_c, ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inr (by omega)),
          ar_update_ne (by norm_num) (by norm_num) _ _ (by omega)]
        exact ⟨rfl, rfl⟩
    · refine ⟨?_, fun i hi => ?_, fun w' hw' he' => ?_⟩
      · rw [ar_c, ar_update_ne (by norm_num) (by norm_num) _ _ (by omega),
          ar_update_ne (by norm_num) (by norm_num) _ _ (by omega)]
        exact hR3
      · rw [hsucc, List.length_append, List.length_singleton] at hi
        rw [ar_c, ar_update_ne (by norm_num) (by norm_num) _ _ (by omega), hsucc]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
        · rw [ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inr (by omega)), hR0 i hi,
            List.getD_append _ _ _ _ hi]
        · subst hi
          rw [ar_update_same, ← hl, List.getD_append_right _ _ _ _ (by omega)]
          simp [← hl]
      · rw [ar_c]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hw' with hw'' | hw''
        · rw [ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inr (by omega)),
            ar_update_ne (by norm_num) (by norm_num) _ _ (by omega), hR1 w' hw'' he']
        · subst hw''
          rw [ar_update_same]
  · intro hc
    simp only [Cond.Holds, hval, val_C] at hc
    have he : ¬ m (1 + j * c.n + w) = 1 := by exact_mod_cast hc
    have hsucc : initA_lst c.n m j (w + 1) = initA_lst c.n m j w := by
      rw [initA_lst_succ, if_neg he, List.append_nil]
    refine Ends.skip' (hfin σ h1 h2 (by rw [hsucc, h3]) hPB h0 hS hRs ⟨hR3, ?_, ?_⟩)
    · rw [hsucc]; exact hR0
    · intro w' hw' he'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hw' with hw'' | hw''
      · exact hR1 w' hw'' he'
      · subst hw''; exact absurd he' he


theorem initA_adj_outer (c : Ctx) (m : ℕ → ℤ) {P : Program} {d : ℕ} (j : ℕ) (hj : j < c.n)
    (σ : State) (hI : initA_adjI c m j σ) :
    Ends c.lim P d
      (wr 3 (V 1) (C 1) ;; .set 3 (C 0) ;;
        forL 2 (C 0) nE (
          .ite (adjE (V 1) (V 2) =' C 1)
            (wr 0 (V 1 *' nE +' V 3) (V 2) ;; wr 1 (V 1 *' nE +' V 2) (V 3) ;; .set 3 (V 3 +' C 1))
            .skip) ;;
        wr 2 (V 1) (V 3)) σ (500 + 250 * c.n)
      (fun σ'' => σ''.loc 1 = j ∧
        initA_adjI c m (j + 1) { σ'' with loc := Function.update σ''.loc 1 ((j : ℤ) + 1) }) := by
  obtain ⟨h1, hPB, h0, hS, hRs⟩ := hI
  have hB0 := c.B_nonneg
  have hnB := c.n_le
  refine Ends.seq' 20 (480 + 250 * c.n) ?_ (by omega)
  refine initA_store (i := j) (by norm_num) hPB h0 (by simp [h1]) (by push_cast; omega) rfl
    (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) (by simp) (by simp; omega) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_
  intro σa hla hma hPBa h0a
  have hSa : Same c.n [0, 1, 2, 3] m σa.mem := by
    rw [hma]; exact hS.trans (Same.store (by simp) (by norm_num) _ _)
  have hRa : initA_Rows c.n m σa.mem j := by
    refine initA_Rows_mono hRs (fun i hi => ?_) (fun i hi => ?_) <;> rw [hma]
    · rw [ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inr (by omega)),
        ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inl (by omega))]
      exact ⟨rfl, rfl⟩
    · rw [ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inl (by omega)),
        ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inl (by omega))]
      exact ⟨rfl, rfl⟩
  have h3a : ar c.n σa.mem 3 j = 1 := by rw [hma, ar_update_same]; simp
  refine Ends.seq' 5 (475 + 250 * c.n) ?_ (by omega)
  refine initA_set hPBa rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) (by simp) (by simp; omega) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_
  intro σb hmb hlb hlob hPBb
  have h1b : σb.loc 1 = j := by rw [hlob 1 (by omega), hla, h1]
  refine Ends.seq' (10 + 209 * c.n) 20 ?_ (by omega)
  refine Ends.forL' 0 c.n (Nat.zero_le _) (initA_adjJ c m j) (fun _ => 200)
    (Expr.safe hPBb c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by simp) ?_ ?_ ?_
    (fun w σ' _ hw hJ => initA_adj_inner c m j hj w hw σ' hJ) ?_ ?_
  · refine ⟨by simp [Function.update_of_ne, h1b], by simp, ?_,
      ⟨locs_update hPBb.1 2 le_rfl hB0, hPBb.2⟩, by simp [hmb, h0a], by simpa [hmb] using hSa,
      by simpa [hmb] using hRa, ?_, ?_, ?_⟩
    · simp [Function.update_of_ne, hlb, initA_lst]
    · simpa [hmb] using h3a
    · intro i hi; simp [initA_lst] at hi
    · intro w' hw'; omega
  · intro w σ' _ _ hJ
    obtain ⟨_, h2', _, hPB', h0', _⟩ := hJ
    exact ⟨h2', Expr.safe hPB' c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))), by simp [nE, h0']⟩
  · intro w σ' _ hw _
    exact c.small_word (by push_cast; omega)
  · intro σ' hJ
    obtain ⟨h1', _, h3', hPB', h0', hS', hRs', hR3', hR0', hR1'⟩ := hJ
    have hlen := initA_lst_len_le c.n m j c.n
    refine initA_store (i := j) (by norm_num) hPB' h0' (by simp [h1']) (by push_cast; omega) rfl
      (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) rfl trivial (by simp [h3']) (by simp [h3']; omega) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_
    intro σc hlc hmc hPBc h0c
    refine ⟨by rw [hlc, h1'], by simp, ⟨locs_update hPBc.1 1 (by positivity) (by push_cast; omega),
      hPBc.2⟩, h0c, ?_, ?_⟩
    · show Same c.n [0, 1, 2, 3] m σc.mem
      rw [hmc]; exact hS'.trans (Same.store (by simp) (by norm_num) _ _)
    · show initA_Rows c.n m σc.mem (j + 1)
      intro v hv
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv | hv
      · have hR : initA_Rows c.n m σc.mem j := by
          refine initA_Rows_mono hRs' (fun i hi => ?_) (fun i hi => ?_) <;> rw [hmc]
          · rw [ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inl (by omega)),
              ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inr (by omega))]
            exact ⟨rfl, rfl⟩
          · rw [ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inl (by omega)),
              ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inl (by omega))]
            exact ⟨rfl, rfl⟩
        exact hR v hv
      · subst hv
        rw [hmc]
        refine ⟨?_, ?_, fun i hi => ?_, fun w hw he => ?_⟩
        · rw [ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inl (by omega))]; exact hR3'
        · rw [ar_update_same]; simp [h3']
        · rw [ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inl (by omega))]; exact hR0' i hi
        · rw [ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inl (by omega))]; exact hR1' w hw he
  · simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, nE, C, Expr.cost, Nat.sub_zero]
    omega

theorem initAdj_ok (c : Ctx) (G : SimpleGraph (Fin c.n)) : S_initAdj c G := by
  intro _ d m _ hstd hinp
  show Ends _ _ _ _ _ (K * (c.n + 1) * (c.n + 1)) _
  have hB0 := c.B_nonneg
  have hnB := c.n_le
  have hPB0 : PB c.B ⟨frame [0], m⟩ := ⟨fun x => by simp [initA_frame0, hB0], hstd.1⟩
  unfold initAdjB
  refine Ends.forL' 0 c.n (Nat.zero_le _) (initA_adjI c m) (fun _ => 500 + 250 * c.n)
    (Expr.safe hPB0 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by simp) ?_ ?_ ?_
    (fun j σ' _ hj hI => initA_adj_outer c m j hj σ' hI) ?_ ?_
  · refine ⟨by simp, ⟨locs_update hPB0.1 1 le_rfl hB0, hPB0.2⟩, hstd.2, Same.refl _ _ _, ?_⟩
    intro v hv; omega
  · intro j σ' _ _ hI
    obtain ⟨h1, hPB, h0, _⟩ := hI
    exact ⟨h1, Expr.safe hPB c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))), by simp [nE, h0]⟩
  · intro j σ' _ hj _
    exact c.small_word (by push_cast; omega)
  · intro σ' hI
    obtain ⟨_, hPB, h0, hS, hRs⟩ := hI
    refine ⟨⟨hPB.2, h0⟩, (hPB.1 0).1, (hPB.1 0).2, hS, initA_adjOK G m σ'.mem hinp hRs⟩
  · simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, nE, C, Expr.cost, Nat.sub_zero, K]
    nlinarith


/-! ## initL -/


theorem initA_clog_le (n : ℕ) : Nat.clog 2 n ≤ n :=
  (Nat.clog_le_iff_le_pow (by norm_num)).2 Nat.lt_two_pow_self.le

set_option maxHeartbeats 1000000 in
theorem initL_ok (c : Ctx) : S_initL c := by
  intro _ d m _ hstd _
  have hS1B : ((sC c.kk - 1 : ℕ) : ℤ) ≤ c.B := by
    have : sC c.kk - 1 ≤ KC c.kk := by
      unfold KC nDig; generalize 2 ^ (sC c.kk - 1) = P; omega
    have := c.hKC; push_cast at this ⊢; omega
  have hpw : ((2 ^ (sC c.kk - 1) : ℕ) : ℤ) ≤ c.B := by
    have : 2 ^ (sC c.kk - 1) ≤ KC c.kk := by
      unfold KC; generalize 2 ^ (sC c.kk - 1) = P; omega
    have h2 := c.hKC
    have h3 : ((2 ^ (sC c.kk - 1) : ℕ) : ℤ) ≤ (KC c.kk : ℤ) := by exact_mod_cast this
    exact h3.trans h2
  set L := Nat.clog 2 c.n with hL
  set S1 := sC c.kk - 1 with hS1
  set s := sC c.kk with hs
  have hNFeq : M.NFof c.kk c.n = L ^ S1 * s ^ (2 ^ S1) := rfl
  have hLeq : M.Lof c.n = L := rfl
  show Ends _ _ _ _ _ (K * (c.n + (S1 + 2 ^ S1) + 2)) _
  have hB0 := c.B_nonneg
  have hnB := c.n_le
  have hnnB := c.nn_le
  have hs1 : 1 ≤ s := by have := c.hk; rw [hs]; unfold sC; omega
  have hLn : L ≤ c.n := initA_clog_le c.n
  have hNFB : ((L ^ S1 * s ^ (2 ^ S1) * (c.n + 1) + 1000 : ℕ) : ℤ) ≤ c.B := by
    have := c.hNF; push_cast; exact this
  have hspow : ∀ j ≤ 2 ^ S1, s ^ j ≤ s ^ (2 ^ S1) := fun j hj => Nat.pow_le_pow_right hs1 hj
  have hNFle : L ^ S1 * s ^ (2 ^ S1) ≤ L ^ S1 * s ^ (2 ^ S1) * (c.n + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hLpow : ∀ t ≤ S1, ((L ^ t : ℕ) : ℤ) ≤ c.B := by
    intro t ht
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · rw [h0]; rcases Nat.eq_zero_or_pos t with ht0 | ht0
      · subst ht0; simp; omega
      · rw [zero_pow (by omega)]; simp; omega
    · have e1 : L ^ t ≤ L ^ S1 := Nat.pow_le_pow_right h0 ht
      have e2 : L ^ S1 ≤ L ^ S1 * s ^ (2 ^ S1) := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
      have : ((L ^ t : ℕ) : ℤ) ≤ ((L ^ S1 * s ^ (2 ^ S1) * (c.n + 1) + 1000 : ℕ) : ℤ) := by
        exact_mod_cast (by omega : L ^ t ≤ L ^ S1 * s ^ (2 ^ S1) * (c.n + 1) + 1000)
      omega
  have hPB0 : PB c.B ⟨frame [0], m⟩ := ⟨fun x => by simp [initA_frame0, hB0], hstd.1⟩
  have hK : K * (c.n + (S1 + 2 ^ S1) + 2) =
      2 + (2 + ((15 * c.n + 5) + (20 + (2 + ((20 * S1 + 10) + (20 * 2 ^ S1 + 10 + 20)))))) +
        (K * (c.n + (S1 + 2 ^ S1) + 2) - (2 + (2 + ((15 * c.n + 5) + (20 + (2 + ((20 * S1 + 10)
          + (20 * 2 ^ S1 + 10 + 20)))))))) := by
    simp only [K]; omega
  rw [hK]
  refine Ends.mono' (T := 2 + (2 + ((15 * c.n + 5) + (20 + (2 + ((20 * S1 + 10) +
    (20 * 2 ^ S1 + 10 + 20))))))) ?_ (by omega) (fun _ h => h)
  unfold initLB
  refine Ends.seq' 2 _ ?_ le_rfl
  refine initA_set hPB0 rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) (by simp) (by simp; omega) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_
  intro σ1 hm1 hl1 hlo1 hPB1
  refine Ends.seq' 2 _ ?_ le_rfl
  refine initA_set hPB1 rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) (by simp) (by simp; omega) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_
  intro σ2 hm2 hl2 hlo2 hPB2
  refine Ends.seq' (15 * c.n + 5) _ ?_ le_rfl
  -- the doubling loop
  refine Ends.while' (fun i σ => σ.loc 1 = i ∧ σ.loc 2 = ((2 ^ i : ℕ) : ℤ) ∧ PB c.B σ ∧ σ.mem = m)
    L (fun _ => 10) ⟨by rw [hlo2 1 (by omega), hl1]; simp, by rw [hl2]; simp, hPB2,
      by rw [hm2, hm1]⟩ ?_ ?_ ?_
  · intro i σ hi hI
    obtain ⟨h1, h2, hPB, hm⟩ := hI
    have hlt : 2 ^ i < c.n := (Nat.lt_clog_iff_pow_lt (by norm_num)).1 hi
    refine ⟨⟨trivial, Expr.safe hPB c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))⟩, ?_, ?_⟩
    · show (V 2).val σ < nE.val σ
      simp only [val_V, val_nE, h2, hm, hstd.2]; exact_mod_cast hlt
    · have h2B : ((2 ^ (i + 1) : ℕ) : ℤ) ≤ c.B := by
        have : 2 ^ (i + 1) ≤ c.n * c.n + 100 := by
          rw [pow_succ]; nlinarith
        have h' : ((2 ^ (i + 1) : ℕ) : ℤ) ≤ ((c.n * c.n + 100 : ℕ) : ℤ) := by exact_mod_cast this
        have := c.hnB; push_cast at h' this ⊢; omega
      refine Ends.seq' 4 4 ?_ (by omega)
      refine initA_set hPB rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) (by simp [h2]) ?_ (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_
      · simp only [val_V, Expr.val, h2, C, Op.eval]; push_cast at h2B ⊢; rw [pow_succ] at h2B
        exact h2B
      intro σa hma hla hloa hPBa
      refine initA_set hPBa rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) ?_ ?_ (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_
      · simp only [Expr.val, V, C, Op.eval, hloa 1 (by omega), h1]; positivity
      · simp only [Expr.val, V, C, Op.eval, hloa 1 (by omega), h1]
        have := hLn; push_cast; omega
      intro σb hmb hlb hlob hPBb
      refine ⟨?_, ?_, hPBb, by rw [hmb, hma, hm]⟩
      · rw [hlb]; simp only [Expr.val, V, C, Op.eval, hloa 1 (by omega), h1]; push_cast; ring
      · rw [hlob 2 (by omega), hla]; simp only [Expr.val, V, C, Op.eval, h2]; push_cast; ring
  · intro σ hI
    obtain ⟨h1, h2, hPB, hm⟩ := hI
    refine ⟨⟨trivial, Expr.safe hPB c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))⟩, ?_, ?_⟩
    · show ¬ (V 2).val σ < nE.val σ
      simp only [val_V, val_nE, h2, hm, hstd.2, not_lt]
      exact_mod_cast Nat.le_pow_clog (by norm_num) c.n
    -- after the loop
    refine Ends.seq' 20 _ ?_ le_rfl
    refine initA_store (i := 0) (by norm_num) hPB (by rw [hm]; exact hstd.2) (by simp) (by simp; omega)
      rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) rfl trivial (by simp [h1]) (by simp [h1]; omega) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_
    intro σa hla hma hPBa h0a
    refine Ends.seq' 2 _ ?_ le_rfl
    refine initA_set hPBa rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) (by simp) (by simp; omega) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_
    intro σb hmb hlb hlob hPBb
    have h1b : σb.loc 1 = L := by rw [hlob 1 (by omega), hla, h1]
    refine Ends.seq' (20 * S1 + 10) _ ?_ le_rfl
    refine Ends.forL' 0 S1 (Nat.zero_le _)
      (fun j σ => σ.loc 4 = j ∧ σ.loc 1 = L ∧ σ.loc 3 = ((L ^ j : ℕ) : ℤ) ∧ PB c.B σ ∧ σ.mem = σb.mem)
      (fun _ => 5) (Expr.safe hPBb c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by simp) ?_ ?_ ?_ ?_ ?_ ?_
    · refine ⟨by simp, by simp [Function.update_of_ne, h1b], ?_,
        ⟨locs_update hPBb.1 4 le_rfl hB0, hPBb.2⟩, rfl⟩
      simp [Function.update_of_ne, hlb]
    · intro j σ _ _ hI
      exact ⟨hI.1, Expr.safe hI.2.2.2.1 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))), rfl⟩
    · intro j σ _ hj _
      exact c.small_word (by push_cast; omega)
    · intro j σ _ hj hI
      obtain ⟨h4, h1', h3, hPB', hm'⟩ := hI
      refine initA_set hPB' rfl (by (first | (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)) | (simp [Light.Expr.eclCLe, ECL.V]))) (by simp [h3, h1']; positivity) ?_ (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_
      · simp only [Expr.val, V, Op.eval, h3, h1']
        have := hLpow (j + 1) (by omega); push_cast at this ⊢; rw [pow_succ] at this; exact this
      intro σ' hm'' hl'' hlo'' hPB''
      refine ⟨by rw [hlo'' 4 (by omega), h4], by simp, by simp [Function.update_of_ne,
        hlo'' 1 (by omega), h1'], ?_, ⟨locs_update hPB''.1 4 (by positivity) ?_, hPB''.2⟩,
        by rw [hm'', hm']⟩
      · simp only [Function.update_of_ne (show (3 : ℕ) ≠ 4 by omega), hl'', Expr.val, V, Op.eval,
          h3, h1']
        push_cast; ring
      · push_cast; omega
    · intro σ hI
      obtain ⟨_, h1', h3, hPB', hm'⟩ := hI
      refine Ends.seq' (20 * 2 ^ S1 + 10) 20 ?_ le_rfl
      refine Ends.forL' 0 (2 ^ S1) (Nat.zero_le _)
        (fun j σ' => σ'.loc 4 = j ∧ σ'.loc 3 = ((L ^ S1 * s ^ j : ℕ) : ℤ) ∧ PB c.B σ' ∧
          σ'.mem = σb.mem)
        (fun _ => 5) (Expr.safe hPB' c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by simp) ?_ ?_ ?_ ?_ ?_ ?_
      · refine ⟨by simp, ?_, ⟨locs_update hPB'.1 4 le_rfl hB0, hPB'.2⟩, hm'⟩
        simp [Function.update_of_ne, h3]
      · intro j σ' _ _ hI
        exact ⟨hI.1, Expr.safe hI.2.2.1 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))), rfl⟩
      · intro j σ' _ hj _
        refine c.small_word ?_
        generalize 2 ^ S1 = P at hj hpw; push_cast; omega
      · intro j σ' _ hj hI
        obtain ⟨h4, h3', hPB'', hm''⟩ := hI
        have hval : ((L ^ S1 * s ^ (j + 1) : ℕ) : ℤ) ≤ c.B := by
          have e1 : L ^ S1 * s ^ (j + 1) ≤ L ^ S1 * s ^ (2 ^ S1) :=
            Nat.mul_le_mul_left _ (hspow (j + 1) (by omega))
          have : ((L ^ S1 * s ^ (j + 1) : ℕ) : ℤ) ≤
              ((L ^ S1 * s ^ (2 ^ S1) * (c.n + 1) + 1000 : ℕ) : ℤ) := by
            exact_mod_cast (by omega : L ^ S1 * s ^ (j + 1) ≤ L ^ S1 * s ^ (2 ^ S1) * (c.n + 1) + 1000)
          omega
        refine initA_set hPB'' rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) (by simp [h3']; positivity) ?_ (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_
        · simp only [Expr.val, V, C, Op.eval, h3']
          push_cast at hval ⊢; rw [pow_succ, ← mul_assoc] at hval; rw [hs]; exact hval
        intro σ'' hm3 hl3 hlo3 hPB3
        refine ⟨by rw [hlo3 4 (by omega), h4], by simp, ?_, ⟨locs_update hPB3.1 4 (by positivity) ?_,
          hPB3.2⟩, by rw [hm3, hm'']⟩
        · simp only [Function.update_of_ne (show (3 : ℕ) ≠ 4 by omega), hl3, Expr.val, V, C, Op.eval,
            h3']
          rw [hs]; push_cast; ring
        · generalize 2 ^ S1 = P at hj hpw; push_cast; omega
      · intro σ' hI
        obtain ⟨_, h3', hPB'', hm''⟩ := hI
        have hNF' : ((L ^ S1 * s ^ (2 ^ S1) : ℕ) : ℤ) ≤ c.B := by
          have : ((L ^ S1 * s ^ (2 ^ S1) : ℕ) : ℤ) ≤
              ((L ^ S1 * s ^ (2 ^ S1) * (c.n + 1) + 1000 : ℕ) : ℤ) := by
            exact_mod_cast (by omega : L ^ S1 * s ^ (2 ^ S1) ≤ L ^ S1 * s ^ (2 ^ S1) * (c.n + 1) + 1000)
          omega
        have h0' : σ'.mem 0 = c.n := by rw [hm'', hmb, h0a]
        refine initA_store (i := 1) (by norm_num) hPB'' h0' (by simp) (by simp; omega)
          rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) rfl trivial (by simp only [val_V, h3']; positivity) (by simp only [val_V, h3']; exact hNF') (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_
        intro σc hlc hmc hPBc h0c
        have hmc' : σc.mem = Function.update (Function.update m (cell c.n 13 0) (L : ℤ))
            (cell c.n 13 1) ((L ^ S1 * s ^ (2 ^ S1) : ℕ) : ℤ) := by
          rw [hmc, hm'', hmb, hma, hm]; simp [h1, h3']
        refine ⟨⟨hPBc.2, h0c⟩, (hPBc.1 0).1, (hPBc.1 0).2, ?_, ?_, ?_, ?_⟩
        · rw [hmc']
          exact (Same.store (by simp) (by norm_num) _ _).trans (Same.store (by simp) (by norm_num) _ _)
        · rw [hmc', ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inr (by omega)),
            ar_update_same, hLeq]
        · rw [hmc', ar_update_same, hNFeq]
        · intro i hi0 hi1
          rw [hmc', ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inr hi1),
            ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inr hi0)]
      · simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, C, Expr.cost, Nat.sub_zero, V]
        omega
    · simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, C, Expr.cost, Nat.sub_zero, V]
      omega
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Cond.cost, nE, C, V, Expr.cost]
    nlinarith


/-! ## initBits -/

/-- parity / half tables are correct below `N`. -/
def initA_PH (n : ℕ) (m : ℕ → ℤ) (N : ℕ) : Prop :=
  ∀ v < N, ar n m 16 v = ((v % 2 : ℕ) : ℤ) ∧ ar n m 17 v = ((v / 2 : ℕ) : ℤ)

/-- Bit rows `v < J` are complete. -/
def initA_Bits (n : ℕ) (m : ℕ → ℤ) (L J : ℕ) : Prop :=
  ∀ v < J, ∀ b < L, ar n m 10 (v * L + b) = if Nat.testBit v b then 1 else 0

/-- Bit row `j` is filled below `Bd`. -/
def initA_BRow (n : ℕ) (m : ℕ → ℤ) (L j Bd : ℕ) : Prop :=
  ∀ b < Bd, ar n m 10 (j * L + b) = if Nat.testBit j b then 1 else 0

theorem initA_bit0 (j : ℕ) : ((j % 2 : ℕ) : ℤ) = if Nat.testBit j 0 then 1 else 0 := by
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one j with h | h <;> simp [h]

theorem initA_bits_loop1 (c : Ctx) (m : ℕ → ℤ) {P : Program} {d : ℕ} (L : ℕ) (σ : State)
    (hPB : PB c.B σ) (h0 : σ.mem 0 = c.n) (h3 : σ.loc 3 = L) (hS : Same c.n [10, 16, 17] m σ.mem)
    (hp0 : ar c.n σ.mem 16 0 = 0) (hh0 : ar c.n σ.mem 17 0 = 0) (Q : State → Prop)
    (hQ : ∀ σ' : State, PB c.B σ' → σ'.mem 0 = c.n → σ'.loc 3 = L →
      Same c.n [10, 16, 17] m σ'.mem → initA_PH c.n σ'.mem c.n → Q σ') :
    Ends c.lim P d
      (forL 1 (C 1) nE (
        .set 4 (V 1 -' C 1) ;;
        wr 16 (V 1) (C 1 -' rdE 16 (V 4)) ;;
        wr 17 (V 1) (rdE 17 (V 4) +' rdE 16 (V 4)))) σ (10 + 110 * c.n) Q := by
  have hB0 := c.B_nonneg
  have hnB := c.n_le
  rcases Nat.eq_zero_or_pos c.n with hn | hn
  · have hPBu : PB c.B { σ with loc := Function.update σ.loc 1 ((1 : ℕ) : ℤ) } :=
      ⟨locs_update hPB.1 1 (by norm_num) (by have := c.B_ge; push_cast; omega), hPB.2⟩
    refine initA_forL_nil 1 0 (by omega) (Expr.safe hPB c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by simp)
      (Expr.safe hPBu c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))))
      (by simp [nE, h0, hn]) ?_ (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega))
    refine hQ _ hPBu h0
      (by simp [Function.update_of_ne, h3]) hS (fun v hv => by omega)
  refine Ends.forL' 1 c.n hn
    (fun j σ' => σ'.loc 1 = j ∧ PB c.B σ' ∧ σ'.mem 0 = c.n ∧ σ'.loc 3 = L ∧
      Same c.n [10, 16, 17] m σ'.mem ∧ initA_PH c.n σ'.mem j)
    (fun _ => 100) (Expr.safe hPB c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by simp) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨by simp, ⟨locs_update hPB.1 1 (by norm_num) (by omega), hPB.2⟩, h0,
      by simp [Function.update_of_ne, h3], hS, fun v hv => ?_⟩
    obtain rfl : v = 0 := by omega
    exact ⟨hp0, hh0⟩
  · intro j σ' _ _ hI
    exact ⟨hI.1, Expr.safe hI.2.1 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))), by simp [nE, hI.2.2.1]⟩
  · intro j σ' _ hj _
    exact c.small_word (by push_cast; omega)
  · intro j σ' hj1 hj hI
    obtain ⟨h1, hPB', h0', h3', hS', hPH⟩ := hI
    refine Ends.seq' 10 90 ?_ (by omega)
    refine initA_set hPB' rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) (by simp [h1]; omega) (by simp [h1]; omega) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_
    intro σa hma hla hloa hPBa
    have h4a : σa.loc 4 = ((j - 1 : ℕ) : ℤ) := by
      rw [hla]; simp [h1]; omega
    have h1a : σa.loc 1 = j := by rw [hloa 1 (by omega), h1]
    have h0a : σa.mem 0 = c.n := by rw [hma, h0']
    obtain ⟨hp, hh⟩ := hPH (j - 1) (by omega)
    have hpv : (rdE 16 (V 4)).val σa = (((j - 1) % 2 : ℕ) : ℤ) := by
      rw [val_rdE h0a 16 (V 4) (j - 1) (by simp [h4a]), arr_eq_ar, hma, hp]
    have hp2 : (((j - 1) % 2 : ℕ) : ℤ) ≤ 1 := by
      have := Nat.mod_lt (j - 1) (show 2 > 0 by norm_num); push_cast; omega
    refine Ends.seq' 40 50 ?_ (by omega)
    refine initA_store (i := j) (by norm_num) hPBa h0a (by simp [h1a]) (by push_cast; omega) rfl
      (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) (by simp only [Expr.val, Op.eval, C, hpv] at *; omega)
      (by simp only [Expr.val, Op.eval, C, hpv] at *; push_cast at *; omega) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_
    intro σb hlb hmb hPBb h0b
    have h4b : σb.loc 4 = ((j - 1 : ℕ) : ℤ) := by rw [hlb, h4a]
    have h1b : σb.loc 1 = j := by rw [hlb, h1a]
    have hpv' : (rdE 16 (V 4)).val σb = (((j - 1) % 2 : ℕ) : ℤ) := by
      rw [val_rdE h0b 16 (V 4) (j - 1) (by simp [h4b]), arr_eq_ar, hmb,
        ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inr (by omega)), hma, hp]
    have hhv' : (rdE 17 (V 4)).val σb = (((j - 1) / 2 : ℕ) : ℤ) := by
      rw [val_rdE h0b 17 (V 4) (j - 1) (by simp [h4b]), arr_eq_ar, hmb,
        ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inl (by omega)), hma, hh]
    have hsum : (((j - 1) / 2 : ℕ) : ℤ) + (((j - 1) % 2 : ℕ) : ℤ) = ((j / 2 : ℕ) : ℤ) := by
      have : (j - 1) / 2 + (j - 1) % 2 = j / 2 := by omega
      exact_mod_cast this
    have hjB : ((j / 2 : ℕ) : ℤ) ≤ c.B := by
      have : j / 2 ≤ c.n := by omega
      have : ((j / 2 : ℕ) : ℤ) ≤ c.n := by exact_mod_cast this
      omega
    refine initA_store (i := j) (by norm_num) hPBb h0b (by simp [h1b]) (by push_cast; omega) rfl
      (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) (by simp only [Expr.val, Op.eval, hpv', hhv', hsum]; positivity)
      (by simp only [Expr.val, Op.eval, hpv', hhv', hsum]; exact hjB) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_
    intro σc hlc hmc hPBc h0c
    refine ⟨by rw [hlc, hlb, h1a], by simp, ⟨locs_update hPBc.1 1 (by positivity)
      (by push_cast; omega), hPBc.2⟩, h0c, ?_, ?_, ?_⟩
    · simp only [Function.update_of_ne (show (3 : ℕ) ≠ 1 by omega)]
      rw [hlc, hlb, hloa 3 (by omega), h3']
    · show Same c.n [10, 16, 17] m σc.mem
      rw [hmc, hmb, hma]
      exact (hS'.trans (Same.store (by simp) (by norm_num) _ _)).trans
        (Same.store (by simp) (by norm_num) _ _)
    · show initA_PH c.n σc.mem (j + 1)
      intro v hv
      rw [hmc, hmb]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv | hv
      · rw [ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inl (by omega)),
          ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inr (by omega)),
          ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inr (by omega)),
          ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inl (by omega)), hma]
        exact hPH v hv
      · subst v
        rw [ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inl (by omega)), ar_update_same,
          ar_update_same]
        refine ⟨?_, by simp only [Expr.val, Op.eval, hpv', hhv', hsum]⟩
        simp only [Expr.val, Op.eval, C, hpv]
        have : j % 2 = 1 - (j - 1) % 2 := by omega
        rw [this]; push_cast [Nat.cast_sub (show (j - 1) % 2 ≤ 1 by omega)]; ring
  · intro σ' hI
    obtain ⟨_, hPB', h0', h3', hS', hPH⟩ := hI
    exact hQ σ' hPB' h0' h3' hS' hPH
  · simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, nE, C, Expr.cost]
    omega


/-- Outer-loop invariant of the bit-table loop. -/
def initA_bitsI (c : Ctx) (m : ℕ → ℤ) (L j : ℕ) (σ : State) : Prop :=
  σ.loc 1 = j ∧ PB c.B σ ∧ σ.mem 0 = c.n ∧ σ.loc 3 = L ∧ Same c.n [10, 16, 17] m σ.mem ∧
    initA_PH c.n σ.mem c.n ∧ initA_Bits c.n σ.mem L j

/-- Inner-loop invariant of the bit-table loop. -/
def initA_bitsJ (c : Ctx) (m : ℕ → ℤ) (L j b : ℕ) (σ : State) : Prop :=
  σ.loc 1 = j ∧ σ.loc 2 = b ∧ PB c.B σ ∧ σ.mem 0 = c.n ∧ σ.loc 3 = L ∧
    Same c.n [10, 16, 17] m σ.mem ∧ initA_PH c.n σ.mem c.n ∧ initA_Bits c.n σ.mem L j ∧
    initA_BRow c.n σ.mem L j b

theorem initA_idx_lt {L j b n : ℕ} (hj : j < n) (hb : b < L) : j * L + b < n * L := by
  have : (j + 1) * L ≤ n * L := Nat.mul_le_mul_right L hj
  rw [Nat.add_mul] at this; omega

theorem initA_idx_ne {L v b j b' : ℕ} (hv : v < j) (hb : b < L) : v * L + b < j * L + b' := by
  have : (v + 1) * L ≤ j * L := Nat.mul_le_mul_right L hv
  rw [Nat.add_mul] at this; omega

theorem initA_idxB (c : Ctx) {L j b : ℕ} (hLn : L ≤ c.n) (hj : j < c.n) (hb : b < L) :
    ((j * L + b : ℕ) : ℤ) ≤ c.B := by
  have e1 := initA_idx_lt hj hb
  have e2 : c.n * L ≤ c.n * c.n := Nat.mul_le_mul_left _ hLn
  have : ((j * L + b : ℕ) : ℤ) ≤ ((c.n * c.n : ℕ) : ℤ) := by exact_mod_cast (by omega : j * L + b ≤ c.n * c.n)
  have := c.nn_le; push_cast at this ⊢; omega

theorem initA_bits_inner (c : Ctx) (m : ℕ → ℤ) {P : Program} {d : ℕ} (L : ℕ) (hLn : L ≤ c.n)
    (j : ℕ) (hj : j < c.n) (b : ℕ) (hb1 : 1 ≤ b) (hb : b < L) (σ : State)
    (hJ : initA_bitsJ c m L j b σ) :
    Ends c.lim P d
      (.set 5 (V 2 -' C 1) ;;
        wr 10 (V 1 *' V 3 +' V 2) (rdE 10 (rdE 17 (V 1) *' V 3 +' V 5))) σ 100
      (fun σ'' => σ''.loc 2 = b ∧
        initA_bitsJ c m L j (b + 1) { σ'' with loc := Function.update σ''.loc 2 ((b : ℤ) + 1) }) := by
  obtain ⟨h1, h2, hPB, h0, h3, hS, hPH, hBits, hRow⟩ := hJ
  have hB0 := c.B_nonneg
  have hnB := c.n_le
  refine Ends.seq' 10 90 ?_ (by omega)
  refine initA_set hPB rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) (by simp [h2]; omega) (by simp [h2]; omega) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_
  intro σa hma hla hloa hPBa
  have h0a : σa.mem 0 = c.n := by rw [hma, h0]
  have h1a : σa.loc 1 = j := by rw [hloa 1 (by omega), h1]
  have h2a : σa.loc 2 = b := by rw [hloa 2 (by omega), h2]
  have h3a : σa.loc 3 = L := by rw [hloa 3 (by omega), h3]
  have h5a : σa.loc 5 = ((b - 1 : ℕ) : ℤ) := by rw [hla]; simp [h2]; omega
  have hj2 : j / 2 < c.n := by omega
  have hhalf : (rdE 17 (V 1)).val σa = ((j / 2 : ℕ) : ℤ) := by
    rw [val_rdE h0a 17 (V 1) j (by simp [h1a]), arr_eq_ar, hma]
    exact (hPH j hj).2
  have hrd : (rdE 10 (rdE 17 (V 1) *' V 3 +' V 5)).val σa =
      if Nat.testBit j b then 1 else 0 := by
    rw [val_rdE h0a 10 _ (j / 2 * L + (b - 1)) (by simp [hhalf, h3a, h5a]), arr_eq_ar, hma]
    have hbit : Nat.testBit j b = Nat.testBit (j / 2) (b - 1) := by
      rw [show b = (b - 1) + 1 by omega, Nat.testBit_add_one]; simp
    rw [hbit]
    rcases Nat.lt_or_ge (j / 2) j with hlt | hge
    · exact hBits (j / 2) hlt (b - 1) (by omega)
    · have hj0 : j / 2 = j := by omega
      rw [hj0]; exact hRow (b - 1) (by omega)
  have hidx : (V 1 *' V 3 +' V 2).val σa = ((j * L + b : ℕ) : ℤ) := by
    simp [h1a, h3a, h2a]
  refine initA_store (i := j * L + b) (by norm_num) hPBa h0a hidx (initA_idxB c hLn hj hb) rfl
    (by (first | (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)) | (simp [Light.Expr.eclCLe, ECL.V]))) rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) (by rw [hrd]; split_ifs <;> norm_num) (by rw [hrd]; split_ifs <;> omega)
    (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_
  intro σb hlb hmb hPBb h0b
  refine ⟨by rw [hlb, h2a], by simp [Function.update_of_ne, hlb, h1a], by simp,
    ⟨locs_update hPBb.1 2 (by positivity) (by push_cast; omega), hPBb.2⟩, h0b,
    by simp [Function.update_of_ne, hlb, h3a], ?_, ?_, ?_, ?_⟩
  · show Same c.n [10, 16, 17] m σb.mem
    rw [hmb, hma]; exact hS.trans (Same.store (by simp) (by norm_num) _ _)
  · intro v hv
    show ar c.n σb.mem 16 v = _ ∧ ar c.n σb.mem 17 v = _
    rw [hmb, ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inl (by omega)),
      ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inl (by omega)), hma]
    exact hPH v hv
  · intro v hv b' hb'
    show ar c.n σb.mem 10 (v * L + b') = _
    rw [hmb, ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inr (by
      have := initA_idx_ne (b' := b) hv hb'; omega)), hma]
    exact hBits v hv b' hb'
  · intro b' hb'
    show ar c.n σb.mem 10 (j * L + b') = _
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb' with hb' | hb'
    · rw [hmb, ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inr (by omega)), hma]
      exact hRow b' hb'
    · subst b'
      rw [hmb, ar_update_same, hrd]

theorem initA_bits_outer (c : Ctx) (m : ℕ → ℤ) {P : Program} {d : ℕ} (L : ℕ) (hLn : L ≤ c.n)
    (j : ℕ) (hj : j < c.n) (σ : State) (hI : initA_bitsI c m L j σ) :
    Ends c.lim P d
      (.ite (C 0 <' V 3) (wr 10 (V 1 *' V 3) (rdE 16 (V 1))) .skip ;;
        forL 2 (C 1) (V 3) (
          .set 5 (V 2 -' C 1) ;;
          wr 10 (V 1 *' V 3 +' V 2) (rdE 10 (rdE 17 (V 1) *' V 3 +' V 5)))) σ (100 + 110 * L)
      (fun σ'' => σ''.loc 1 = j ∧
        initA_bitsI c m L (j + 1) { σ'' with loc := Function.update σ''.loc 1 ((j : ℤ) + 1) }) := by
  obtain ⟨h1, hPB, h0, h3, hS, hPH, hBits⟩ := hI
  have hB0 := c.B_nonneg
  have hnB := c.n_le
  have hLB : (L : ℤ) ≤ c.B := by have : (L : ℤ) ≤ c.n := by exact_mod_cast hLn
                                 omega
  -- the state after the first statement
  refine Ends.seq' 40 (60 + 110 * L) (Q := fun σ'' => σ''.loc 1 = j ∧
    initA_bitsI c m L (j + 1) { σ'' with loc := Function.update σ''.loc 1 ((j : ℤ) + 1) })
    (Ends.mono' (Q := fun σa => σa.loc 1 = j ∧ PB c.B σa ∧ σa.mem 0 = c.n ∧ σa.loc 3 = L ∧
      Same c.n [10, 16, 17] m σa.mem ∧ initA_PH c.n σa.mem c.n ∧ initA_Bits c.n σa.mem L j ∧
      (0 < L → initA_BRow c.n σa.mem L j 1)) ?_ le_rfl ?_) (by omega)
  · refine Ends.ite' 35 ⟨Expr.safe hPB c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))), trivial⟩ ?_ ?_ (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega))
    · intro hc
      simp only [Cond.Holds, val_C, val_V, h3, Nat.cast_zero, Nat.cast_pos] at hc
      refine initA_store (i := j * L) (by norm_num) hPB h0 (by simp [h1, h3]) ?_ rfl (by (first | (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)) | (simp [Light.Expr.eclCLe, ECL.V])))
        rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) (hPB.2 _).1 (hPB.2 _).2 (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_
      · have := initA_idxB c hLn hj (b := 0) hc; simpa using this
      intro σa hla hma hPBa h0a
      have hpar : (rdE 16 (V 1)).val σ = if Nat.testBit j 0 then 1 else 0 := by
        rw [val_rdE h0 16 (V 1) j (by simp [h1]), arr_eq_ar, (hPH j hj).1, initA_bit0]
      refine ⟨by rw [hla, h1], hPBa, h0a, by rw [hla, h3], ?_, ?_, ?_, fun _ => ?_⟩
      · rw [hma]; exact hS.trans (Same.store (by simp) (by norm_num) _ _)
      · intro v hv
        rw [hma, ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inl (by omega)),
          ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inl (by omega))]
        exact hPH v hv
      · intro v hv b' hb'
        rw [hma, ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inr (by
          have := initA_idx_ne (b' := 0) hv hb'; omega))]
        exact hBits v hv b' hb'
      · intro b' hb'
        obtain rfl : b' = 0 := by omega
        rw [hma, Nat.add_zero, ar_update_same, hpar]
    · intro hc
      simp only [Cond.Holds, val_C, val_V, h3, Nat.cast_zero, Nat.cast_pos, not_lt] at hc
      exact Ends.skip' ⟨h1, hPB, h0, h3, hS, hPH, hBits, fun h => by omega⟩
  · rintro σa ⟨h1a, hPBa, h0a, h3a, hSa, hPHa, hBitsa, hRowa⟩
    have hfin : ∀ σ' : State, σ'.loc 1 = j → PB c.B σ' → σ'.mem 0 = c.n → σ'.loc 3 = L →
        Same c.n [10, 16, 17] m σ'.mem → initA_PH c.n σ'.mem c.n → initA_Bits c.n σ'.mem L j →
        initA_BRow c.n σ'.mem L j L → σ'.loc 1 = j ∧
          initA_bitsI c m L (j + 1) { σ' with loc := Function.update σ'.loc 1 ((j : ℤ) + 1) } := by
      intro σ' a1 a2 a3 a4 a5 a6 a7 a8
      refine ⟨a1, by simp, ⟨locs_update a2.1 1 (by positivity) (by push_cast; omega), a2.2⟩, a3,
        by simp [Function.update_of_ne, a4], a5, a6, fun v hv b hb => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv | hv
      · exact a7 v hv b hb
      · subst v; exact a8 b hb
    rcases Nat.eq_zero_or_pos L with hL0 | hL0
    · have hPBu : PB c.B { σa with loc := Function.update σa.loc 2 ((1 : ℕ) : ℤ) } :=
        ⟨locs_update hPBa.1 2 (by norm_num) (by have := c.B_ge; push_cast; omega), hPBa.2⟩
      refine initA_forL_nil 1 0 (by omega) (Expr.safe hPBa c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by simp)
        (Expr.safe hPBu c.hl _ rfl trivial)
        (by simp [Function.update_of_ne, h3a, hL0]) ?_ (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega))
      exact hfin _ (by simp [Function.update_of_ne, h1a]) hPBu h0a
        (by simp [Function.update_of_ne, h3a]) hSa hPHa hBitsa (fun b hb => by omega)
    · refine Ends.forL' 1 L hL0 (initA_bitsJ c m L j) (fun _ => 100)
        (Expr.safe hPBa c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by simp) ?_ ?_ ?_
        (fun b σ' hb1 hb hJ => initA_bits_inner c m L hLn j hj b hb1 hb σ' hJ) ?_ ?_
      · exact ⟨by simp [Function.update_of_ne, h1a], by simp,
          ⟨locs_update hPBa.1 2 (by norm_num) (by have := c.B_ge; push_cast; omega), hPBa.2⟩,
          h0a, by simp [Function.update_of_ne, h3a], hSa, hPHa, hBitsa, hRowa hL0⟩
      · intro b σ' _ _ hJ
        exact ⟨hJ.2.1, Expr.safe hJ.2.2.1 c.hl _ rfl trivial, by simp [hJ.2.2.2.2.1]⟩
      · intro b σ' _ hb _
        exact c.small_word (by push_cast; omega)
      · intro σ' hJ
        obtain ⟨a1, _, a2, a3, a4, a5, a6, a7, a8⟩ := hJ
        exact hfin σ' a1 a2 a3 a4 a5 a6 a7 a8
      · simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, C, V, Expr.cost]
        omega

theorem initBits_ok (c : Ctx) : S_initBits c := by
  intro _ d m _ hstd hpre
  obtain ⟨h13, h16, h17⟩ := hpre
  set L := M.Lof c.n with hL
  show Ends _ _ _ _ _ (K * (c.n + 1) * (L + 2)) _
  have hB0 := c.B_nonneg
  have hnB := c.n_le
  have hLn : L ≤ c.n := initA_clog_le c.n
  have hPB0 : PB c.B ⟨frame [0], m⟩ := ⟨fun x => by simp [initA_frame0, hB0], hstd.1⟩
  have hT : 15 + ((10 + 110 * c.n) + (7 + c.n * (109 + 110 * L))) ≤ K * (c.n + 1) * (L + 2) := by
    simp only [K]; nlinarith
  refine Ends.mono' ?_ hT (fun _ h => h)
  unfold initBitsB
  refine Ends.seq' 15 _ ?_ le_rfl
  refine initA_set hPB0 rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) ?_ ?_ (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_
  · rw [val_rdE hstd.2 13 (C 0) 0 (by simp), arr_eq_ar]; exact (hstd.1 _).1
  · rw [val_rdE hstd.2 13 (C 0) 0 (by simp), arr_eq_ar]; exact (hstd.1 _).2
  intro σ1 hm1 hl1 hlo1 hPB1
  have h31 : σ1.loc 3 = L := by
    rw [hl1, val_rdE hstd.2 13 (C 0) 0 (by simp), arr_eq_ar, h13]
  refine Ends.seq' (10 + 110 * c.n) _ ?_ le_rfl
  refine initA_bits_loop1 c m L σ1 hPB1 (by rw [hm1]; exact hstd.2) h31 (by rw [hm1]; exact Same.refl _ _ _)
    (by rw [hm1]; exact h16) (by rw [hm1]; exact h17) _ ?_
  intro σ2 hPB2 h02 h32 hS2 hPH2
  refine Ends.forL' 0 c.n (Nat.zero_le _) (initA_bitsI c m L) (fun _ => 100 + 110 * L)
    (Expr.safe hPB2 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by simp) ?_ ?_ ?_
    (fun j σ' _ hj hI => initA_bits_outer c m L hLn j hj σ' hI) ?_ ?_
  · exact ⟨by simp, ⟨locs_update hPB2.1 1 le_rfl hB0, hPB2.2⟩, h02,
      by simp [Function.update_of_ne, h32], hS2, hPH2, fun v hv => by omega⟩
  · intro j σ' _ _ hI
    exact ⟨hI.1, Expr.safe hI.2.1 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))), by simp [nE, hI.2.2.1]⟩
  · intro j σ' _ hj _
    exact c.small_word (by push_cast; omega)
  · intro σ' hI
    obtain ⟨_, hPB', h0', _, hS', _, hBits'⟩ := hI
    exact ⟨⟨hPB'.2, h0'⟩, (hPB'.1 0).1, (hPB'.1 0).2, hS', hBits'⟩
  · simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, nE, C, Expr.cost, Nat.sub_zero]
    ring_nf; omega

end ECL


