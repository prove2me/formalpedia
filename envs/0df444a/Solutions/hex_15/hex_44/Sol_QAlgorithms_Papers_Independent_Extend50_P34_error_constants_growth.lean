-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P34.error_constants_growth
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T01:34:48.416575+00:00
-- url     : https://prove2.me/submissions/968ff032-0f81-4e1b-8276-d21cca603845
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_0f.hex_a7.Def_QAlgorithms_Papers_Independent_Extend50_P34
import Theorems.hex_29.hex_dd.Thm_KWSpectrum_Estimator_eq_2_4_projections
import Theorems.hex_d2.hex_e8.Thm_QAlgorithms_Papers_Independent_Extend50_P34_star_power_central_expansion

set_option maxRecDepth 1000
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open scoped BigOperators Matrix
open QAlgorithms QAlgorithms.Schur
open QAlgorithms.Papers.Independent.Extend50.P34

namespace ErrorBounds

attribute [local instance] Classical.propDecidable

-- The Young symmetrizer calculation used in the proof of Lemma 4.9.
private abbrev row {n : ℕ} {L : YoungDiagram} (e : Fin n ≃ L.cells) (i : Fin n) : ℕ :=
  (e i).val.1

private abbrev col {n : ℕ} {L : YoungDiagram} (e : Fin n ≃ L.cells) (i : Fin n) : ℕ :=
  (e i).val.2

private lemma rowCol_injective {n : ℕ} {L : YoungDiagram} (e : Fin n ≃ L.cells) :
    Function.Injective (fun i => (row e i, col e i)) :=
  fun _ _ h => e.injective (Subtype.ext h)

/-- When the transported columns meet every row in distinct positions, the
resulting row-column incidences equal those of the original Young diagram. -/
private lemma transported_cells {n : ℕ} {L : YoungDiagram} (e : Fin n ≃ L.cells)
    (p : Equiv.Perm (Fin n))
    (hp : Function.Injective (fun i => (row e (p i), col e i))) (i : Fin n) :
    (row e (p i), col e i) ∈ L := by
  let fiber (q : Equiv.Perm (Fin n)) (j r : ℕ) :=
    ((Finset.univ : Finset (Fin n)).filter fun x => col e x < j).filter (fun x => row e (q x) = r)
  have card_id (j r : ℕ) : (fiber 1 j r).card = min j (L.rowLen r) := by
    rw [← Finset.card_range (min j (L.rowLen r))]
    apply Finset.card_bij (fun x _ => col e x)
    · intro x hx
      have hx' : col e x < j ∧ row e x = r := ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2, (Finset.mem_filter.mp hx).2⟩
      have hm : (row e x, col e x) ∈ L := (e x).property
      exact Finset.mem_range.mpr (lt_min hx'.1 (hx'.2 ▸ YoungDiagram.mem_iff_lt_rowLen.mp hm))
    · intro x hx y hy hxy
      have hx' : col e x < j ∧ row e x = r := ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2, (Finset.mem_filter.mp hx).2⟩
      have hy' : col e y < j ∧ row e y = r := ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2, (Finset.mem_filter.mp hy).2⟩
      exact rowCol_injective e (Prod.ext (hx'.2.trans hy'.2.symm) hxy)
    · intro c hc
      have hc' := lt_min_iff.mp (Finset.mem_range.mp hc)
      let x : Fin n := e.symm ⟨(r,c), YoungDiagram.mem_iff_lt_rowLen.mpr hc'.2⟩
      have he : e x = ⟨(r,c), YoungDiagram.mem_iff_lt_rowLen.mpr hc'.2⟩ := e.apply_symm_apply _
      refine ⟨x, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simpa only [col, he] using hc'.1
        · simp only [Equiv.Perm.one_apply, row, he]
      · simp [col, he]
  have card_le (j r : ℕ) : (fiber p j r).card ≤ (fiber 1 j r).card := by
    rw [card_id]
    apply le_min
    · suffices (fiber p j r).card ≤ (Finset.range j).card by simpa using this
      apply Finset.card_le_card_of_injOn (col e)
      · intro x hx
        exact Finset.mem_range.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      · intro x hx y hy hxy
        exact hp (Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hxy)
    · rw [L.rowLen_eq_card]
      apply Finset.card_le_card_of_injOn (fun x => (e (p x)).val)
      · intro x hx
        exact Finset.mem_filter.mpr ⟨(e (p x)).property, (Finset.mem_filter.mp hx).2⟩
      · intro x _ y _ hxy
        exact p.injective (e.injective (Subtype.ext hxy))
  let rows := Finset.univ.image (row e)
  have card_sum (q : Equiv.Perm (Fin n)) (j : ℕ) :
      (∑ r ∈ rows, (fiber q j r).card) =
        ((Finset.univ : Finset (Fin n)).filter fun x => col e x < j).card := by
    symm
    exact Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ (q x)))
  let r := row e (p i)
  let j := L.rowLen r
  have hr : r ∈ rows := Finset.mem_image_of_mem _ (Finset.mem_univ (p i))
  have hcards : (fiber p j r).card = (fiber 1 j r).card := by
    have hs := (card_sum p j).trans (card_sum 1 j).symm
    rw [← Finset.sum_erase_add _ _ hr, ← Finset.sum_erase_add _ _ hr] at hs
    have hle : (∑ a ∈ rows.erase r, (fiber p j a).card) ≤
        ∑ a ∈ rows.erase r, (fiber 1 j a).card := Finset.sum_le_sum (fun a _ => card_le j a)
    have := card_le j r
    omega
  let fullRow := (Finset.univ : Finset (Fin n)).filter (fun x => row e (p x) = r)
  have hfull : fullRow.card ≤ L.rowLen r := by
    rw [L.rowLen_eq_card]
    apply Finset.card_le_card_of_injOn (fun x => (e (p x)).val)
    · intro x hx
      exact Finset.mem_filter.mpr ⟨(e (p x)).property, (Finset.mem_filter.mp hx).2⟩
    · intro x _ y _ hxy
      exact p.injective (e.injective (Subtype.ext hxy))
  have hsub : fiber p j r ⊆ fullRow := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  have hset := Finset.eq_of_subset_of_card_le hsub (by
    rw [hcards, card_id, min_self]
    exact hfull)
  have hi : i ∈ fiber p j r := by
    rw [hset]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  exact YoungDiagram.mem_iff_lt_rowLen.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2

private abbrev IsRow {n : ℕ} {L : YoungDiagram} (e : Fin n ≃ L.cells)
    (a : Equiv.Perm (Fin n)) : Prop := ∀ i, row e (a i) = row e i

private abbrev IsCol {n : ℕ} {L : YoungDiagram} (e : Fin n ≃ L.cells)
    (b : Equiv.Perm (Fin n)) : Prop := ∀ i, col e (b i) = col e i

private def sgn {n : ℕ} (p : Equiv.Perm (Fin n)) : ℂ :=
  (((Equiv.Perm.sign p : ℤˣ) : ℤ) : ℂ)

private lemma sgn_mul {n : ℕ} (a b : Equiv.Perm (Fin n)) : sgn (a * b) = sgn a * sgn b := by
  simp [sgn]

private lemma sgn_one {n : ℕ} : sgn (1 : Equiv.Perm (Fin n)) = 1 := by simp [sgn]

private lemma sgn_swap {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    sgn (Equiv.swap i j) = -1 := by simp [sgn, Equiv.Perm.sign_swap h]

private lemma swap_preserves {α β : Type*} [DecidableEq α] (f : α → β)
    {i j : α} (h : f i = f j) (x : α) : f (Equiv.swap i j x) = f x := by
  by_cases hx : x = i
  · subst x; simpa using h.symm
  by_cases hy : x = j
  · subst x; simpa using h
  rw [Equiv.swap_apply_of_ne_of_ne hx hy]

/-- A function with the row and column symmetries is determined by its identity value. -/
private lemma double_coset_value {n : ℕ} {L : YoungDiagram} (e : Fin n ≃ L.cells)
    (f : Equiv.Perm (Fin n) → ℂ)
    (hrow : ∀ a, IsRow e a → ∀ p, f (a * p) = f p)
    (hcol : ∀ b, IsCol e b → ∀ p, f (p * b) = sgn b * f p)
    (p : Equiv.Perm (Fin n)) :
    f p = f 1 * ∑ a ∈ Finset.univ.filter (IsRow e), ∑ b ∈ Finset.univ.filter (IsCol e),
      if p = a * b then sgn b else 0 := by
  classical
  by_cases hi : Function.Injective (fun i => (row e (p i), col e i))
  · let map (i : Fin n) : Fin n := e.symm ⟨_, transported_cells e p hi i⟩
    have hmap (i : Fin n) : (e (map i)).val = (row e (p i), col e i) := by
      dsimp [map]
      rw [e.apply_symm_apply]
    have hmap_inj : Function.Injective map := by
      intro i j h
      apply hi
      exact (hmap i).symm.trans ((congrArg (fun x => (e x).val) h).trans (hmap j))
    let b : Equiv.Perm (Fin n) := Equiv.ofBijective map ⟨hmap_inj,
      Finite.injective_iff_surjective.mp hmap_inj⟩
    let a := p * b⁻¹
    have hbRow (i : Fin n) : row e (b i) = row e (p i) := by
      change row e (map i) = row e (p i)
      exact (Prod.mk.inj (hmap i)).1
    have hb : IsCol e b := by
      intro i
      change col e (map i) = col e i
      exact (Prod.mk.inj (hmap i)).2
    have ha : IsRow e a := by
      intro i
      simpa [a, Equiv.Perm.mul_apply] using (hbRow (b⁻¹ i)).symm
    have hprod : a * b = p := inv_mul_cancel_right p b
    have uniq : ∀ a' b', IsRow e a' → IsCol e b' → a' * b' = p → a' = a ∧ b' = b := by
      intro a' b' ha' hb' heq
      have hbEq : b' = b := by
        ext i : 1
        refine rowCol_injective e (a₁ := b' i) (a₂ := b i) ?_
        apply Prod.ext
        · change row e (b' i) = row e (b i)
          rw [hbRow, ← heq, Equiv.Perm.mul_apply, ha']
        · change col e (b' i) = col e (b i)
          rw [hb', hb]
      subst b'
      exact ⟨mul_right_cancel (heq.trans hprod.symm), rfl⟩
    have hval : f p = sgn b * f 1 := by
      rw [← hprod, hrow a ha]
      simpa only [one_mul] using hcol b hb 1
    rw [hval]
    rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
    · rw [if_pos hprod.symm, mul_comm]
    · intro b' hb' hne
      exact if_neg (fun h => hne ((uniq a b' ha (Finset.mem_filter.mp hb').2 h.symm).2))
    · intro hn
      exact (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)).elim
    · intro a' ha' hne
      apply Finset.sum_eq_zero
      intro b' hb'
      exact if_neg (fun h => hne ((uniq a' b' (Finset.mem_filter.mp ha').2
        (Finset.mem_filter.mp hb').2 h.symm).1))
    · intro hn
      exact (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)).elim
  · obtain ⟨i, j, hij, hne⟩ : ∃ i j : Fin n,
        (row e (p i), col e i) = (row e (p j), col e j) ∧ i ≠ j := by
      simpa [Function.Injective, and_assoc] using hi
    have hr : IsRow e (Equiv.swap (p i) (p j)) := swap_preserves (row e) ((Prod.mk.inj hij).1)
    have hc : IsCol e (Equiv.swap i j) := swap_preserves (col e) ((Prod.mk.inj hij).2)
    have hswap : Equiv.swap (p i) (p j) * p = p * Equiv.swap i j := by
      ext x : 1
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def, p.injective.eq_iff]
      split_ifs <;> simp_all
    have hf := (hrow _ hr p).symm.trans ((congrArg f hswap).trans (hcol _ hc p))
    rw [sgn_swap hne, neg_one_mul] at hf
    have hzero : f p = 0 := by linear_combination hf / 2
    rw [hzero]
    symm
    apply mul_eq_zero.mpr
    right
    apply Finset.sum_eq_zero
    intro a ha
    apply Finset.sum_eq_zero
    intro b hb
    apply if_neg
    intro h
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    rw [h, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ha', ha'] at hij
    exact hne (b.injective (rowCol_injective e (Prod.ext ((Prod.mk.inj hij).1)
      ((hb' i).trans (((Prod.mk.inj hij).2).trans (hb' j).symm)))))

private abbrev G (n : ℕ) := Equiv.Perm (Fin n)

private def sandwich {d n : ℕ} (Y : Partition d n) (k : G n → ℂ) (g : G n) : ℂ :=
  ∑ a ∈ rowPermutations Y, ∑ b ∈ columnPermutations Y, sgn b * k (a⁻¹ * g * b⁻¹)

private lemma mul_preserves {n : ℕ} {α : Type*} (f : Fin n → α) {a b : G n}
    (ha : ∀ i, f (a i) = f i) (hb : ∀ i, f (b i) = f i) (i : Fin n) :
    f ((a * b) i) = f i := (ha (b i)).trans (hb i)

private lemma inv_preserves {n : ℕ} {α : Type*} (f : Fin n → α) {a : G n}
    (ha : ∀ i, f (a i) = f i) (i : Fin n) : f (a⁻¹ i) = f i := by
  simpa using (ha (a⁻¹ i)).symm

private lemma sandwich_row {d n : ℕ} (Y : Partition d n) (k : G n → ℂ)
    (x : G n) (hx : IsRow (cellNumbering Y).symm x) (g : G n) :
    sandwich Y k (x * g) = sandwich Y k g := by
  unfold sandwich
  apply Finset.sum_bij (fun a _ => x⁻¹ * a)
  · intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mul_preserves _ (inv_preserves _ hx)
      (Finset.mem_filter.mp ha).2⟩
  · intro a _ b _ h
    exact mul_left_cancel h
  · intro a ha
    exact ⟨x * a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      mul_preserves _ hx (Finset.mem_filter.mp ha).2⟩, inv_mul_cancel_left x a⟩
  · intro a _
    apply Finset.sum_congr rfl
    intro b _
    simp only [mul_inv_rev, inv_inv, mul_assoc]

private lemma sandwich_col {d n : ℕ} (Y : Partition d n) (k : G n → ℂ)
    (x : G n) (hx : IsCol (cellNumbering Y).symm x) (g : G n) :
    sandwich Y k (g * x) = sgn x * sandwich Y k g := by
  unfold sandwich
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_bij (fun b _ => b * x⁻¹)
  · intro b hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mul_preserves _
      (Finset.mem_filter.mp hb).2 (inv_preserves _ hx)⟩
  · intro b _ c _ h
    exact mul_right_cancel h
  · intro b hb
    exact ⟨b * x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      mul_preserves _ (Finset.mem_filter.mp hb).2 hx⟩, mul_inv_cancel_right b x⟩
  · intro b _
    rw [mul_inv_rev, inv_inv]
    have hsign : sgn b = sgn x * sgn (b * x⁻¹) := by
      rw [mul_comm, ← sgn_mul, inv_mul_cancel_right]
    rw [← mul_assoc (sgn x), ← hsign]
    simp only [mul_assoc]

private def kernel {n : ℕ} (k : G n → ℂ) : Matrix (G n) (G n) ℂ :=
  fun g h => k (g * h⁻¹)

/-- A class kernel acts by a scalar on the Young symmetrizer image. -/
private lemma kernel_young {d n : ℕ} (Y : Partition d n) (k : G n → ℂ)
    (hk : ∀ a b, k (a * b) = k (b * a)) :
    kernel k * youngRightOperator Y = (sandwich Y k 1) • youngRightOperator Y := by
  ext g h
  have hentry : (kernel k * youngRightOperator Y) g h = sandwich Y k (h⁻¹ * g) := by
    simp only [Matrix.mul_apply, kernel, youngRightOperator, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    unfold sandwich
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    change k (g * (h * a * b)⁻¹) * sgn b = sgn b * k (a⁻¹ * (h⁻¹ * g) * b⁻¹)
    rw [mul_comm, mul_inv_rev, mul_inv_rev]
    congr 1
    calc
      k (g * (b⁻¹ * (a⁻¹ * h⁻¹))) = k ((g * b⁻¹) * (a⁻¹ * h⁻¹)) := by simp [mul_assoc]
      _ = k ((a⁻¹ * h⁻¹) * (g * b⁻¹)) := hk _ _
      _ = _ := by simp [mul_assoc]
  rw [hentry, double_coset_value (cellNumbering Y).symm (sandwich Y k)
    (sandwich_row Y k) (sandwich_col Y k)]
  simp only [Matrix.smul_apply, smul_eq_mul, youngRightOperator, Matrix.of_apply, sgn, rowPermutations, columnPermutations, mul_assoc, inv_mul_eq_iff_eq_mul]

private lemma kernel_projection {d n : ℕ} (Y : Partition d n) (k : G n → ℂ)
    (hk : ∀ a b, k (a * b) = k (b * a)) :
    kernel k * spechtProjection Y = (sandwich Y k 1) • spechtProjection Y := by
  have hfix (x : EuclideanSpace ℂ (G n)) :
      (Matrix.toEuclideanLin (kernel k)) ((spechtSpace Y).starProjection x) =
        (sandwich Y k 1) • (spechtSpace Y).starProjection x := by
    obtain ⟨y, hy⟩ : (spechtSpace Y).starProjection x ∈ spechtSpace Y := Submodule.coe_mem _
    rw [← hy]
    calc
      _ = Matrix.toEuclideanLin (kernel k * youngRightOperator Y) y := by
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
      _ = _ := by rw [kernel_young Y k hk, map_smul, LinearMap.smul_apply]
  ext g h
  have h := congrArg (fun x : EuclideanSpace ℂ (G n) => x g) (hfix (ket h))
  simpa only [Matrix.mul_apply, Matrix.smul_apply, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, spechtProjection, Matrix.of_apply, ket, EuclideanSpace.inner_single_left,
    PiLp.smul_apply, smul_eq_mul, map_one, one_mul] using h

private lemma fullCycle_inv {n : ℕ} (p : G n) : fullCycle p⁻¹ = fullCycle p := by
  simp [fullCycle, Equiv.Perm.cycleType_inv]

private lemma leftRegular_kernel {n : ℕ} (k : G n → ℂ) (u : G n) :
    (∑ w : G n, k (u * w) • leftRegular w) = leftRegular u⁻¹ * kernel k := by
  apply Matrix.ext
  intro g h
  have hr : (leftRegular u⁻¹ * kernel k) g h = k ((u * g) * h⁻¹) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (u * g)]
    · simp [leftRegular, kernel]
    · intro z _ hz
      have hz' : g ≠ u⁻¹ * z := fun he => hz (by rw [he, mul_inv_cancel_left])
      simp [leftRegular, hz']
    · simp
  rw [hr, Matrix.sum_apply, Finset.sum_eq_single (g * h⁻¹)]
  · simp [leftRegular, mul_assoc]
  · intro w _ hw
    have hw' : g ≠ w * h := fun he => hw (by rw [he, mul_inv_cancel_right])
    simp [leftRegular, hw']
  · simp

private lemma rowcol_trivial {d n : ℕ} (Y : Partition d n) (a b : G n)
    (ha : a ∈ rowPermutations Y) (hb : b ∈ columnPermutations Y)
    (hab : (1 : G n) = 1 * a * b) : b = 1 := by
  have ha' := (Finset.mem_filter.mp ha).2
  have hb' := (Finset.mem_filter.mp hb).2
  refine Equiv.ext fun i => ?_
  have h1 : a (b i) = i := by
    have h := congrArg (fun p : G n => p i) hab.symm
    simpa only [one_mul, Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using h
  have hr := ha' (b i)
  rw [h1] at hr
  exact rowCol_injective (cellNumbering Y).symm (Prod.ext hr.symm (hb' i))

private lemma young_one_one {d n : ℕ} (Y : Partition d n) : youngRightOperator Y 1 1 = 1 := by
  have hr : (1 : G n) ∈ rowPermutations Y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩
  have hc : (1 : G n) ∈ columnPermutations Y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩
  unfold youngRightOperator
  rw [Matrix.of_apply, Finset.sum_eq_single_of_mem 1 hr]
  · rw [Finset.sum_eq_single_of_mem 1 hc]
    · simp
    · intro b hb hne
      exact if_neg (fun h => hne (rowcol_trivial Y 1 b hr hb h))
  · intro a ha hne
    apply Finset.sum_eq_zero
    intro b hb
    apply if_neg
    intro h
    have hb1 := rowcol_trivial Y a b ha hb h
    subst b
    exact hne (by simpa using h.symm)

private lemma specht_finrank_ne_zero {d n : ℕ} (Y : Partition d n) :
    Module.finrank ℂ (spechtSpace Y) ≠ 0 := by
  intro h0
  have hbot := Submodule.finrank_eq_zero.mp h0
  let v := Matrix.toEuclideanLin (youngRightOperator Y) (EuclideanSpace.single (1 : G n) (1 : ℂ))
  have hv : v ∈ spechtSpace Y := LinearMap.mem_range_self _ _
  rw [hbot, Submodule.mem_bot] at hv
  have h1 : v (1 : G n) = 1 := by
    simp [v, Matrix.toLpLin_apply, young_one_one]
  rw [hv] at h1
  simp at h1

private lemma spechtCharacter_one {d n : ℕ} (Y : Partition d n) :
    spechtCharacter Y 1 = (Module.finrank ℂ (spechtSpace Y) : ℂ) := by
  unfold spechtCharacter
  have hL : leftRegular (1 : G n) = 1 := by
    apply Matrix.ext
    intro g h
    simp [leftRegular, Matrix.one_apply]
  rw [hL, Matrix.one_mul]
  let K := spechtSpace Y
  let P : EuclideanSpace ℂ (G n) →ₗ[ℂ] EuclideanSpace ℂ (G n) := K.starProjection.toLinearMap
  have htrace : LinearMap.trace ℂ _ P = (Module.finrank ℂ K : ℂ) := by
    have hP : P = K.subtype ∘ₗ K.orthogonalProjectionOnto.toLinearMap := rfl
    rw [hP, LinearMap.trace_comp_comm']
    have hid : K.orthogonalProjectionOnto.toLinearMap ∘ₗ K.subtype = LinearMap.id := by
      ext x
      simp
    rw [hid, LinearMap.trace_id]
  rw [← htrace, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (G n) ℂ)]
  simp [Matrix.trace, spechtProjection, P, K, ket, EuclideanSpace.basisFun_apply]

private lemma tp_mul {d n : ℕ} (p q : G n) :
    tensorPermutation d n (p * q) = tensorPermutation d n p * tensorPermutation d n q := by
  ext y x
  simp only [tensorPermutation, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

private lemma coeff_convolution {d n : ℕ} (Y : Partition d n) (k : G n → ℂ)
    (hk : ∀ a b, k (a * b) = k (b * a)) (p : G n) :
    (∑ w : G n, k (p * w) * spechtCharacter Y w) =
      sandwich Y k 1 * spechtCharacter Y p⁻¹ := by
  unfold spechtCharacter
  simp only [← smul_eq_mul (a := k _), ← Matrix.trace_smul, ← Matrix.smul_mul,
    ← Matrix.trace_sum, ← Matrix.sum_mul]
  rw [leftRegular_kernel, Matrix.mul_assoc, kernel_projection Y k hk, Matrix.mul_smul,
    Matrix.trace_smul]
  rfl

private lemma scalar_value {d n : ℕ} (Y : Partition d n) (k : G n → ℂ)
    (hk : ∀ a b, k (a * b) = k (b * a)) :
    sandwich Y k 1 = (∑ w : G n, k w * spechtCharacter Y w) /
      (Module.finrank ℂ (spechtSpace Y) : ℂ) := by
  have h := coeff_convolution Y k hk 1
  simp only [one_mul, inv_one, spechtCharacter_one] at h
  rw [h, mul_div_cancel_right₀]
  exact_mod_cast specht_finrank_ne_zero Y

private def tensorSum {d n : ℕ} (k : G n → ℂ) : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  ∑ p : G n, k p • tensorPermutation d n p

/-- A central permutation sum acts on the isotypic projector by its normalized character. -/
private lemma tensorSum_scalar {d n : ℕ} (Y : Partition d n) (k : G n → ℂ)
    (hk : ∀ a b, k (a * b) = k (b * a)) :
    tensorSum (d := d) k * isotypicProjector Y = (sandwich Y k 1) • isotypicProjector Y := by
  let c (w : G n) := spechtCharacter Y w⁻¹
  have hcoeff (w : G n) : (∑ p : G n, k p * c (p⁻¹ * w)) = sandwich Y k 1 * c w := by
    rw [← Equiv.sum_comp (Equiv.mulLeft w)]
    simpa only [Equiv.coe_mulLeft, c, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] using coeff_convolution Y k hk w
  have hprod : tensorSum (d := d) k * tensorSum c = (sandwich Y k 1) • tensorSum c := by
    unfold tensorSum
    simp only [Matrix.sum_mul, Finset.smul_sum, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, ← tp_mul, smul_smul]
    have hswap (p : G n) :
        (∑ s : G n, (k p * c s) • tensorPermutation d n (p * s)) =
          ∑ w : G n, (k p * c (p⁻¹ * w)) • tensorPermutation d n w := by
      rw [← Equiv.sum_comp (Equiv.mulLeft p) (fun w : G n =>
        (k p * c (p⁻¹ * w)) • tensorPermutation d n w)]
      simp only [Equiv.coe_mulLeft, inv_mul_cancel_left]
    rw [Finset.sum_comm]
    simp_rw [mul_comm (c _) (k _), hswap]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, hcoeff]
  change tensorSum k * ((_ : ℂ) • tensorSum c) = (_ : ℂ) • ((_ : ℂ) • tensorSum c)
  rw [Matrix.mul_smul, hprod, smul_comm]

private lemma projection_adjoint {d n : ℕ} (Y : Partition d n) :
    (spechtProjection Y)ᴴ = spechtProjection Y := by
  apply Matrix.ext
  intro i j
  let K := spechtSpace Y
  change star (inner ℂ (ket j) (K.starProjection (ket i))) =
    inner ℂ (ket i) (K.starProjection (ket j))
  exact (inner_conj_symm (𝕜 := ℂ) (K.starProjection (ket i)) (ket j)).trans
    (K.inner_starProjection_left_eq_right (ket i) (ket j))

private lemma regular_adjoint {n : ℕ} (p : G n) : (leftRegular p)ᴴ = leftRegular p⁻¹ := by
  apply Matrix.ext
  intro i j
  have he : j = p * i ↔ i = p⁻¹ * j := by
    constructor <;> intro h <;> rw [h] <;> group
  rw [Matrix.conjTranspose_apply]
  simp only [leftRegular, Matrix.of_apply, he]
  split_ifs <;> simp

private lemma lr_one (n : ℕ) : leftRegular (1 : G n) = 1 := by
  ext i j
  simp [leftRegular, Matrix.one_apply]

private lemma lr_mul {n : ℕ} (p q : G n) : leftRegular (p * q) = leftRegular p * leftRegular q := by
  ext i j
  simp only [leftRegular, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_assoc]

private lemma class_specht {d n : ℕ} (Y : Partition d n) (a p : G n) :
    spechtCharacter Y (a * p * a⁻¹) = spechtCharacter Y p := by
  let A := leftRegular a
  let B := leftRegular a⁻¹
  let P := spechtProjection Y
  let J := youngRightOperator Y
  have commJ (b : G n) : leftRegular b * J = J * leftRegular b := by
    ext i j
    have h : (leftRegular b * J) i j = J (b⁻¹ * i) j := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (b⁻¹ * i)]
      · simp [leftRegular]
      · intro z _ hz
        have : i ≠ b * z := fun e => hz (by rw [e, inv_mul_cancel_left])
        simp [leftRegular, this]
      · simp
    rw [h, Matrix.mul_apply]
    simp only [leftRegular, Matrix.of_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [J, youngRightOperator, Matrix.of_apply, inv_mul_eq_iff_eq_mul, mul_assoc]
  have hfix (b : G n) (x : EuclideanSpace ℂ (G n)) (hx : x ∈ spechtSpace Y) :
      Matrix.toEuclideanLin (leftRegular b) x ∈ spechtSpace Y := by
    obtain ⟨y, rfl⟩ := hx
    refine ⟨Matrix.toEuclideanLin (leftRegular b) y, ?_⟩
    change _ = Matrix.toEuclideanLin (leftRegular b) (Matrix.toEuclideanLin J y)
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
      using congrArg (fun M => Matrix.toEuclideanLin M y) (commJ b).symm
  have fixed (b : G n) : P * leftRegular b * P = leftRegular b * P := by
    ext i j
    have hx := hfix b ((spechtSpace Y).starProjection (ket j)) (Submodule.coe_mem _)
    have h := congrArg (fun z : EuclideanSpace ℂ (G n) => z i)
      ((spechtSpace Y).starProjection_eq_self_iff.mpr hx)
    have hP (z : EuclideanSpace ℂ (G n)) : Matrix.toEuclideanLin P z =
        (spechtSpace Y).starProjection z := by
      have e : P = LinearMap.toMatrix (PiLp.basisFun 2 ℂ (G n)) (PiLp.basisFun 2 ℂ (G n))
          (spechtSpace Y).starProjection.toLinearMap := by
        ext r s
        simp [P, spechtProjection, LinearMap.toMatrix_apply, ket, EuclideanSpace.inner_single_left]
      rw [e]
      exact congrArg (fun L : EuclideanSpace ℂ (G n) →ₗ[ℂ] EuclideanSpace ℂ (G n) => L z)
        (by rw [Matrix.toEuclideanLin, Matrix.toLpLin_eq_toLin, Matrix.toLin_toMatrix])
    have hent (M : Matrix (G n) (G n) ℂ) : Matrix.toEuclideanLin M (ket j) i = M i j := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, ket]
    rw [← hent (P * leftRegular b * P), ← hent (leftRegular b * P)]
    have hmul (M N : Matrix (G n) (G n) ℂ) (z : EuclideanSpace ℂ (G n)) :
        Matrix.toEuclideanLin (M * N) z = Matrix.toEuclideanLin M (Matrix.toEuclideanLin N z) := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    simpa only [hmul, hP] using h
  have adj (b : G n) : (leftRegular b)ᴴ = leftRegular b⁻¹ := by
    apply Matrix.ext
    intro i j
    have e : j = b * i ↔ i = b⁻¹ * j := by
      constructor <;> intro h <;> rw [h] <;> group
    rw [Matrix.conjTranspose_apply]
    simp only [leftRegular, Matrix.of_apply, e]
    split_ifs <;> simp
  have hcomm : Commute P A := by
    have h := congrArg Matrix.conjTranspose (fixed a⁻¹)
    simp only [Matrix.conjTranspose_mul, projection_adjoint, P, adj, inv_inv] at h
    change P * A = A * P
    rw [← fixed a, Matrix.mul_assoc]
    exact h.symm
  have hBA : B * A = 1 := by rw [← lr_mul, inv_mul_cancel, lr_one]
  have hBP : B * P = P * B := by
    have h := congrArg Matrix.conjTranspose hcomm.eq
    simpa only [Matrix.conjTranspose_mul, projection_adjoint, P, A, adj] using h
  unfold spechtCharacter
  rw [lr_mul, lr_mul]
  change (A * leftRegular p * B * P).trace = _
  rw [Matrix.mul_assoc (A * leftRegular p), hBP, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm _ B, Matrix.mul_assoc A, ← Matrix.mul_assoc B, hBA, one_mul]

private lemma cycle_specht {d n : ℕ} (Y : Partition d n) {p w : G n}
    (h : fullCycle p = fullCycle w) : spechtCharacter Y p = spechtCharacter Y w := by
  have hc : p.cycleType = w.cycleType := by
    have := congrArg (Multiset.filter (fun k : ℕ => 1 < k)) h
    have hf (s : G n) : (fullCycle s).filter (fun k : ℕ => 1 < k) = s.cycleType := by
      have hfilter : (Multiset.replicate (n - s.support.card) 1).filter (fun k : ℕ => 1 < k) = 0 := by
        apply Multiset.filter_eq_nil.mpr
        intro k hk
        obtain rfl := Multiset.eq_of_mem_replicate hk
        exact lt_irrefl _
      rw [fullCycle, Multiset.filter_add, hfilter, add_zero]
      exact Multiset.filter_eq_self.mpr (fun _ h => Equiv.Perm.two_le_of_mem_cycleType h)
    simpa only [hf] using this
  obtain ⟨a, ha⟩ := isConj_iff.mp (Equiv.Perm.isConj_of_cycleType_eq hc)
  rw [← ha, class_specht]

private lemma specht_real {d n : ℕ} (Y : Partition d n) (p : G n) :
    ((spechtCharacter Y p).re : ℂ) = spechtCharacter Y p := by
  have h := cycle_specht Y (fullCycle_inv p)
  have hc : star (spechtCharacter Y p) = spechtCharacter Y p⁻¹ := by
    unfold spechtCharacter
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, projection_adjoint,
      regular_adjoint, Matrix.trace_mul_comm]
  apply Complex.ext
  · simp
  · have hi := congrArg Complex.im (hc.trans h)
    simp only [Complex.star_def, Complex.conj_im] at hi
    simpa using (show 0 = (spechtCharacter Y p).im by linarith)

private lemma classCharacter_eq {d : ℕ} {L : YoungDiagram} (hL : L.colLen 0 ≤ d) (p : G L.card) :
    (classCharacter L (fullCycle p) : ℂ) = spechtCharacter (⟨L, rfl, hL⟩ : Partition d L.card) p := by
  let S := (Finset.univ : Finset (G L.card)).filter (fun w => fullCycle w = fullCycle p)
  have hpos : S.card ≠ 0 := (Finset.card_pos.mpr ⟨p, by simp [S]⟩).ne'
  have heq : ∀ w ∈ S, character L w = character L p := by
    intro w hw
    exact congrArg Complex.re (cycle_specht (ownShape L) (Finset.mem_filter.mp hw).2)
  change (((∑ w ∈ S, character L w) / S.card : ℝ) : ℂ) = _
  rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ (by exact_mod_cast hpos),
    character, specht_real]
  rfl

private lemma rowLens_total (mu : YoungDiagram) : (mu.rowLens : Multiset ℕ).sum = mu.card := by
  let f : ℕ × ℕ → ℕ := Prod.fst
  have hmem (c : ℕ × ℕ) (hc : c ∈ mu.cells) : f c ∈ Finset.range (mu.colLen 0) := by
    exact Finset.mem_range.mpr (YoungDiagram.mem_iff_lt_colLen.mp (mu.up_left_mem le_rfl (Nat.zero_le _) hc))
  have h := Finset.card_eq_sum_card_fiberwise hmem
  change mu.rowLens.sum = mu.cells.card
  rw [h, YoungDiagram.rowLens]
  have hr (N : ℕ) : ((List.range N).map mu.rowLen).sum = ∑ i ∈ Finset.range N, mu.rowLen i := by
    induction N with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp
  rw [hr]
  apply Finset.sum_congr rfl
  intro x _
  rw [YoungDiagram.rowLen_eq_card]
  rfl

private lemma fullCycle_of_parts {n : ℕ} (p : Multiset ℕ) (hs : p.sum = n)
    (hp : ∀ x ∈ p, 0 < x) : ∃ w : G n, fullCycle w = p := by
  let q := p.filter (fun x => 1 < x)
  have hq (x : ℕ) (hx : x ∈ q) : 2 ≤ x := (Multiset.mem_filter.mp hx).2
  have hsplit : q + Multiset.replicate (p.count 1) 1 = p := by
    have hf : p.filter (fun x => ¬ 1 < x) = p.filter (1 = ·) := by
      apply Multiset.filter_congr
      intro x hx
      have := hp x hx
      omega
    rw [← Multiset.filter_eq, ← hf]
    exact Multiset.filter_add_not _ _
  have hsum := congrArg Multiset.sum hsplit
  simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one, hs] at hsum
  obtain ⟨w, hw⟩ := (Equiv.Perm.exists_with_cycleType_iff (Fin n)).mpr
    ⟨by simp only [Fintype.card_fin]; omega, hq⟩
  refine ⟨w, ?_⟩
  have hsupp : w.support.card = q.sum := by rw [← hw, Equiv.Perm.sum_cycleType]
  rw [fullCycle, hw, hsupp, show n - q.sum = p.count 1 by omega, hsplit]

private lemma col_le_card (L : YoungDiagram) : L.colLen 0 ≤ L.card := by
  rw [YoungDiagram.colLen_eq_card]
  exact Finset.card_le_card (Finset.filter_subset _ _)

private lemma row_le_card (L : YoungDiagram) (i : ℕ) : L.rowLen i ≤ L.card := by
  rw [YoungDiagram.rowLen_eq_card]
  exact Finset.card_le_card (Finset.filter_subset _ _)

private lemma diagrams_mem_iff (d n : ℕ) (L : YoungDiagram) :
    L ∈ diagrams d n ↔ L.card = n ∧ L.colLen 0 ≤ d := by
  unfold diagrams
  constructor
  · intro h
    obtain ⟨Y, _, rfl⟩ := Finset.mem_image.mp h
    exact Y.property
  · intro h
    exact Finset.mem_image.mpr ⟨⟨L, h⟩, Finset.mem_univ _, rfl⟩

private lemma diagramsLE_mem_iff (D : ℕ) (L : YoungDiagram) :
    L ∈ diagramsLE D ↔ L.card ≤ D := by
  unfold diagramsLE
  simp only [Finset.mem_biUnion, Finset.mem_range, diagrams_mem_iff]
  constructor
  · rintro ⟨s, hs, he, _⟩
    omega
  · intro h
    exact ⟨L.card, by omega, rfl, (col_le_card L).trans h⟩

private def rowEncoding (D : ℕ) (L : YoungDiagram) (hL : L.card ≤ D) : Fin D → Fin (D+1) :=
  fun i => ⟨L.rowLen i, Nat.lt_succ_of_le ((row_le_card L i).trans hL)⟩

private lemma rowEncoding_injective (D : ℕ) (L K : YoungDiagram) (hL : L.card ≤ D)
    (hK : K.card ≤ D) (h : rowEncoding D L hL = rowEncoding D K hK) : L = K := by
  have hrows (i : ℕ) : L.rowLen i = K.rowLen i := by
    by_cases hi : i < D
    · exact congrArg (fun f : Fin D → Fin (D+1) => (f ⟨i, hi⟩).val) h
    · have hz (M : YoungDiagram) (hM : M.card ≤ D) : M.rowLen i = 0 := by
        by_contra! hpos
        have hc : (i,0) ∈ M := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hpos)
        exact hi ((YoungDiagram.mem_iff_lt_colLen.mp hc).trans_le ((col_le_card M).trans hM))
      rw [hz L hL, hz K hK]
  ext c
  rcases c with ⟨i,j⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, hrows]

private lemma card_diagramsLE_bound (D : ℕ) : (diagramsLE D).card ≤ (D+1)^D := by
  let map (L : diagramsLE D) := rowEncoding D L ((diagramsLE_mem_iff D L).mp L.property)
  have hinj : Function.Injective map := by
    intro L K h
    exact Subtype.ext (rowEncoding_injective _ _ _ _ _ h)
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective map hinj

private lemma card_partition_bound (D n : ℕ) (hn : n ≤ D) (d : ℕ) :
    Fintype.card (Partition d n) ≤ (D+1)^D := by
  let emb : Partition d n → diagramsLE D := fun Y =>
    ⟨Y.val, (diagramsLE_mem_iff D Y.val).mpr (Y.property.1.trans_le hn)⟩
  have h : Fintype.card (Partition d n) ≤ Fintype.card (diagramsLE D) :=
    Fintype.card_le_of_injective emb (fun _ _ he => Subtype.ext (congrArg (fun z : diagramsLE D => z.val) he))
  exact (h.trans_eq (Fintype.card_coe _)).trans (card_diagramsLE_bound D)

private lemma rowLens_injective_multiset {L K : YoungDiagram} (h : (L.rowLens : Multiset ℕ) = K.rowLens) :
    L = K := by
  have hp := Quotient.exact h
  have he := List.Perm.eq_of_pairwise' L.rowLens_sorted.pairwise K.rowLens_sorted.pairwise hp
  rw [← YoungDiagram.ofRowLens_to_rowLens_eq_self (μ := L),
      ← YoungDiagram.ofRowLens_to_rowLens_eq_self (μ := K)]
  simp only [he]

private lemma starPower_bound (D k : ℕ) (L : YoungDiagram) (hL : L.card ≤ D) :
    |starPower k L| ≤ (D : ℝ) * (2 * (D : ℝ)^k) := by
  unfold starPower starShift
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ Finset.range (L.colLen 0), 2 * (D : ℝ)^k := by
      apply Finset.sum_le_sum
      intro i hi
      have hiD : i + 1 ≤ D := (Finset.mem_range.mp hi).trans_le ((col_le_card L).trans hL)
      have hiR : (i : ℝ) + 1 ≤ D := by exact_mod_cast hiD
      have hrow : (L.rowLen i : ℝ) ≤ D := by exact_mod_cast (row_le_card L i).trans hL
      have hx : |(L.rowLen i : ℝ) - ((i : ℝ) + 1) - (-1/2)| ≤ D := by
        apply abs_le.mpr
        constructor <;> linarith [show (0 : ℝ) ≤ i by positivity, show (0 : ℝ) ≤ L.rowLen i by positivity]
      have hy : |-((i : ℝ) + 1) - (-1/2)| ≤ D := by
        apply abs_le.mpr
        constructor <;> linarith [show (0 : ℝ) ≤ i by positivity]
      refine (abs_sub_le _ 0 _).trans ?_
      simp only [sub_zero, zero_sub, abs_neg]
      rw [abs_pow, abs_pow, two_mul]
      exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) hx _) (pow_le_pow_left₀ (abs_nonneg _) hy _)
    _ = (L.colLen 0 : ℝ) * (2 * (D : ℝ)^k) := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (col_le_card L).trans hL) (by positivity)

private def cycleClass (n : ℕ) (m : Multiset ℕ) : Finset (G n) :=
  Finset.univ.filter (fun p => fullCycle p = m)

private def extensionType (n : ℕ) (mu : YoungDiagram) : Multiset ℕ :=
  (mu.rowLens : Multiset ℕ) + Multiset.replicate (n - mu.card) 1

private def sharpKernel (n : ℕ) (mu : YoungDiagram) (p : G n) : ℝ :=
  if mu.card ≤ n ∧ p ∈ cycleClass n (extensionType n mu) then
    falling n mu.card / (cycleClass n (extensionType n mu)).card else 0

private def sharpOperator (d n : ℕ) (mu : YoungDiagram) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  tensorSum (d := d) (fun p => (sharpKernel n mu p : ℂ))

private lemma fullCycle_conj {n : ℕ} (a p : G n) : fullCycle (a * p * a⁻¹) = fullCycle p := by
  simp [fullCycle, Equiv.Perm.cycleType_conj]

private lemma fullCycle_mul_comm {n : ℕ} (a b : G n) : fullCycle (a * b) = fullCycle (b * a) := by
  have h := fullCycle_conj a (b * a)
  simpa only [← mul_assoc a b a, mul_assoc (a * b), mul_inv_cancel, mul_one] using h

private lemma sharp_action {d n : ℕ} (Y : Partition d n) (mu : YoungDiagram) :
    sharpOperator d n mu * isotypicProjector Y = (sharp mu Y.val : ℂ) • isotypicProjector Y := by
  classical
  have hk (a b : G n) : ((sharpKernel n mu (a*b) : ℝ) : ℂ) = (sharpKernel n mu (b*a) : ℂ) := by
    simp only [sharpKernel, cycleClass, Finset.mem_filter, Finset.mem_univ, true_and, fullCycle_mul_comm a b]
  unfold sharpOperator
  rw [tensorSum_scalar Y _ hk, scalar_value Y _ hk]
  congr 1
  obtain ⟨L, hLn, hLd⟩ := Y
  subst n
  unfold sharp sharpParts
  rw [rowLens_total]
  by_cases h : mu.card ≤ L.card
  · rw [if_pos h]
    have hite (p : G L.card) : ((sharpKernel L.card mu p : ℝ) : ℂ) =
        if p ∈ cycleClass L.card (extensionType L.card mu) then
          ((falling L.card mu.card / (cycleClass L.card (extensionType L.card mu)).card : ℝ) : ℂ)
        else 0 := by
      by_cases hp : p ∈ cycleClass L.card (extensionType L.card mu) <;> simp [sharpKernel, h, hp]
    simp_rw [hite, ite_mul, zero_mul, ← Finset.sum_filter]
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
    have hL (w : G L.card) : spechtCharacter (⟨L, rfl, hLd⟩ : Partition d L.card) w =
        (character L w : ℂ) := (specht_real (⟨L, rfl, hLd⟩ : Partition d L.card) w).symm
    simp_rw [hL]
    push_cast
    unfold classCharacter extensionType cycleClass dim ownShape
    push_cast
    ring_nf
    rfl
  · simp [sharpKernel, h]

private lemma projection_entry_le_one {d n : ℕ} (Y : Partition d n) (x y : Fin n → Fin d) :
    ‖isotypicProjector Y x y‖ ≤ 1 := by
  classical
  let P := isotypicProjector Y
  have h := KWSpectrum.Estimator.eq_2_4_projections Y
  have hH : Pᴴ = P := h.2.1
  have hid : P * P = P := h.2.2.1
  have hsum (x : Fin n → Fin d) : ∑ z, ‖P x z‖^2 = (P x x).re := by
    have he := congrArg (fun M : Matrix _ _ ℂ => (M x x).re) (show P * Pᴴ = P by rw [hH,hid])
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
      Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm] using he
  have hdiag (Y : Partition d n) (x : Fin n → Fin d) : 0 ≤ (isotypicProjector Y x x).re := by
    have h := KWSpectrum.Estimator.eq_2_4_projections Y
    let Q := isotypicProjector Y
    have he := congrArg (fun M : Matrix _ _ ℂ => (M x x).re)
      (show Q * Qᴴ = Q by rw [show Qᴴ = Q from h.2.1, show Q * Q = Q from h.2.2.1])
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.star_def,
      Complex.mul_conj, Complex.ofReal_re] at he
    have hz (z : Fin n → Fin d) : 0 ≤ (Complex.normSq (Q x z)) := Complex.normSq_nonneg _
    rw [← he]
    exact Finset.sum_nonneg fun z _ => hz z
  have hd : (P x x).re ≤ 1 := by
    have hh := congrArg (fun M : Matrix _ _ ℂ => (M x x).re) h.2.2.2.2.1
    simp only [Matrix.sum_apply, Complex.re_sum, Matrix.one_apply_eq, Complex.one_re] at hh
    rw [← hh]
    exact Finset.single_le_sum (fun Z _ => hdiag Z x) (Finset.mem_univ Y)
  have hy : ‖P x y‖^2 ≤ ∑ z, ‖P x z‖^2 :=
    Finset.single_le_sum (f := fun z => ‖P x z‖^2) (fun z _ => sq_nonneg _) (Finset.mem_univ y)
  rw [hsum] at hy
  change ‖P x y‖ ≤ 1
  nlinarith [norm_nonneg (P x y), hy.trans hd]

private def identityWord (n : ℕ) : Fin n → Fin n := fun i => i

private lemma tensorSum_entry (n : ℕ) (s : G n → ℂ) (p : G n) :
    tensorSum (d := n) s (identityWord n ∘ p.symm) (identityWord n) = s p := by
  classical
  have he (w : G n) : (identityWord n ∘ p.symm) = (identityWord n ∘ w.symm) ↔ w = p := by
    constructor
    · intro h
      have h' : p.symm = w.symm := Equiv.ext fun i => congrFun h i
      exact (congrArg Equiv.symm h').symm
    · rintro rfl
      rfl
  simp only [tensorSum, Matrix.sum_apply, Matrix.smul_apply, tensorPermutation, Matrix.of_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, he, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private lemma recovery_operator (n : ℕ) (s : Finset YoungDiagram) (a : YoungDiagram → ℝ)
    (f : YoungDiagram → ℝ) (hr : ∀ Y : Partition n n,
      ∑ mu ∈ s, a mu * sharp mu Y.val = f Y.val) (Y₀ : Partition n n) (p : G n) :
    (∑ mu ∈ s, (a mu : ℂ) * (sharpKernel n mu p : ℂ)) =
      ∑ Y : Partition n n, (f Y.val : ℂ) *
        isotypicProjector Y (identityWord n ∘ p.symm) (identityWord n) := by
  let A : Matrix (Fin n → Fin n) (Fin n → Fin n) ℂ :=
    ∑ mu ∈ s, (a mu : ℂ) • sharpOperator n n mu
  have hP : ∑ Y : Partition n n, isotypicProjector Y = 1 :=
    (KWSpectrum.Estimator.eq_2_4_projections Y₀).2.2.2.2.1
  have hA (Y : Partition n n) : A * isotypicProjector Y = (f Y.val : ℂ) • isotypicProjector Y := by
    change (∑ mu ∈ s, (a mu : ℂ) • sharpOperator n n mu) * isotypicProjector Y = _
    simp only [Matrix.sum_mul, Matrix.smul_mul, sharp_action, smul_smul]
    rw [← Finset.sum_smul, ← hr Y]
    push_cast
    rfl
  have hsum : A = ∑ Y : Partition n n, (f Y.val : ℂ) • isotypicProjector Y := by
    rw [← Finset.sum_congr rfl (fun Y (_ : Y ∈ Finset.univ) => hA Y), ← Matrix.mul_sum, hP, mul_one]
  simpa [A, Matrix.sum_apply, Matrix.smul_apply, sharpOperator, tensorSum_entry, smul_eq_mul]
    using congrArg (fun M : Matrix _ _ ℂ => M (identityWord n ∘ p.symm) (identityWord n)) hsum

private lemma recovery_error (D n : ℕ) (hn : n ≤ D) (s : Finset YoungDiagram) (a : YoungDiagram → ℚ)
    (f : YoungDiagram → ℝ) (F : ℝ) (hF : 0 ≤ F)
    (hbound : ∀ Y : Partition n n, |f Y.val| ≤ F)
    (hr : ∀ Y : Partition n n, ∑ mu ∈ s, (a mu : ℝ) * sharp mu Y.val = f Y.val)
    (Y₀ : Partition n n) (p : G n) :
    |∑ mu ∈ s, (a mu : ℝ) * sharpKernel n mu p| ≤ ((D+1 : ℕ) : ℝ)^D * F := by
  have h := recovery_operator n s (fun mu => (a mu : ℝ)) f hr Y₀ p
  calc
    _ = ‖(∑ mu ∈ s, ((a mu : ℝ) : ℂ) * (sharpKernel n mu p : ℂ))‖ := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real]
      push_cast
      rfl
    _ = ‖∑ Y : Partition n n, (f Y.val : ℂ) *
          isotypicProjector Y (identityWord n ∘ p.symm) (identityWord n)‖ := by rw [h]
    _ ≤ ∑ Y : Partition n n, ‖(f Y.val : ℂ) *
          isotypicProjector Y (identityWord n ∘ p.symm) (identityWord n)‖ := norm_sum_le _ _
    _ ≤ ∑ _Y : Partition n n, F := by
      apply Finset.sum_le_sum
      intro Y _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (projection_entry_le_one Y _ _) (abs_nonneg _)).trans
        (by simpa using hbound Y)
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_partition_bound D n hn n) hF

private lemma sharpKernel_scaled (n : ℕ) (mu nu : YoungDiagram)
    (p : G n) (hp : fullCycle p = (nu.rowLens : Multiset ℕ)) :
    sharpKernel n mu p * ((cycleClass n (nu.rowLens : Multiset ℕ)).card / (n.factorial : ℝ)) =
      if mu.card ≤ n ∧ extensionType n mu = (nu.rowLens : Multiset ℕ) then
        falling n mu.card / n.factorial else 0 := by
  classical
  have hp' : p ∈ cycleClass n (nu.rowLens : Multiset ℕ) := by simp [cycleClass, hp]
  have hcp : 0 < ((cycleClass n (nu.rowLens : Multiset ℕ)).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨p, hp'⟩)
  by_cases h : mu.card ≤ n ∧ extensionType n mu = (nu.rowLens : Multiset ℕ)
  · have hm : p ∈ cycleClass n (extensionType n mu) := h.2.symm ▸ hp'
    rw [if_pos h, sharpKernel, if_pos ⟨h.1, hm⟩, h.2]
    field_simp
  · have hm : ¬(mu.card ≤ n ∧ p ∈ cycleClass n (extensionType n mu)) := by
      intro hc
      apply h
      exact ⟨hc.1, (Finset.mem_filter.mp hc.2).2.symm.trans hp⟩
    simp [sharpKernel, hm, h]

private lemma coefficient_recovery (D : ℕ) (s : Finset YoungDiagram) (a : YoungDiagram → ℚ)
    (f : YoungDiagram → ℝ) (F : ℝ) (hF : 0 ≤ F)
    (hbound : ∀ L : YoungDiagram, L.card ≤ D → |f L| ≤ F)
    (hr : ∀ L : YoungDiagram, ∑ mu ∈ s, (a mu : ℝ) * sharp mu L = f L)
    (nu : YoungDiagram) (hnu : nu.card ≤ D) :
    |∑ mu ∈ s, if mu.card ≤ nu.card ∧ extensionType nu.card mu = (nu.rowLens : Multiset ℕ) then
          (a mu : ℝ) * (falling nu.card mu.card / nu.card.factorial) else 0| ≤
      (((D+1 : ℕ) : ℝ)^D * F) := by
  classical
  let n := nu.card
  let Y₀ : Partition n n := ⟨nu, rfl, col_le_card nu⟩
  obtain ⟨p, hp⟩ := fullCycle_of_parts (nu.rowLens : Multiset ℕ) (rowLens_total nu)
    (fun x hx => nu.pos_of_mem_rowLens x hx)
  let t : ℝ := (cycleClass n (nu.rowLens : Multiset ℕ)).card / (n.factorial : ℝ)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    have h := Finset.card_le_univ (cycleClass n (nu.rowLens : Multiset ℕ))
    rw [Fintype.card_perm, Fintype.card_fin] at h
    exact_mod_cast h
  have h := recovery_error D n hnu s a f F hF
    (fun Y => hbound Y.val (Y.property.1.trans_le hnu)) (fun Y => hr Y.val) Y₀ p
  have heq : (∑ mu ∈ s, if mu.card ≤ n ∧ extensionType n mu = (nu.rowLens : Multiset ℕ) then
          (a mu : ℝ) * (falling n mu.card / n.factorial) else 0) =
      (∑ mu ∈ s, (a mu : ℝ) * sharpKernel n mu p) * t := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro mu _
    rw [mul_assoc, sharpKernel_scaled n mu nu p hp]
    split <;> simp
  rw [heq, abs_mul, abs_of_nonneg ht0]
  exact (mul_le_mul_of_nonneg_left ht1 (abs_nonneg _)).trans (by simpa using h)

private lemma falling_ratio_le_one (n m : ℕ) (hm : m ≤ n) :
    falling n m / (n.factorial : ℝ) ≤ 1 := by
  apply (div_le_one (by positivity)).mpr
  unfold falling
  have h := Nat.factorial_mul_descFactorial hm
  exact_mod_cast (calc
    n.descFactorial m = 1 * n.descFactorial m := by simp
    _ ≤ (n-m).factorial * n.descFactorial m := Nat.mul_le_mul_right _ (Nat.factorial_pos _)
    _ = n.factorial := h)

private lemma coefficient_bound_by_values (D : ℕ) (a : YoungDiagram →₀ ℚ)
    (f : YoungDiagram → ℝ) (F : ℝ) (hF : 0 ≤ F)
    (hrep : ∀ L : YoungDiagram, observable a L = f L)
    (hS : ∀ mu ∈ a.support, mu.card ≤ D)
    (hFbound : ∀ L : YoungDiagram, L.card ≤ D → |f L| ≤ F) :
    ∑ mu ∈ a.support, |(a mu : ℝ)| ≤
      (((D+1 : ℕ) : ℝ)^D) * (F * (2 * (((D+1 : ℕ) : ℝ)^D))^(D+1)) := by
  classical
  let P : ℝ := (((D+1 : ℕ) : ℝ)^D)
  have hP : 1 ≤ P := one_le_pow₀ (by exact_mod_cast (Nat.succ_pos D) : (1 : ℝ) ≤ (((D+1 : ℕ) : ℝ)))
  have hPu : 1 ≤ 2*P := by linarith
  have hcount : (a.support.card : ℝ) ≤ P := by
    have hin : a.support ⊆ diagramsLE D := fun mu h => (diagramsLE_mem_iff D mu).mpr (hS mu h)
    dsimp [P]
    exact_mod_cast (Finset.card_le_card hin).trans (card_diagramsLE_bound D)
  have hentry (n : ℕ) : ∀ nu ∈ a.support, nu.card = n → |(a nu : ℝ)| ≤ F * (2*P)^(n+1) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro nu hnu hcard
      have hrec := coefficient_recovery D a.support a f F hF hFbound (fun L => hrep L) nu (hS _ hnu)
      let g (mu : YoungDiagram) : ℝ :=
        if mu.card ≤ nu.card ∧ extensionType nu.card mu = (nu.rowLens : Multiset ℕ) then
          (a mu : ℝ) * (falling nu.card mu.card / nu.card.factorial) else 0
      have hg : g nu = (a nu : ℝ) := by
        have hfac : (nu.card.factorial : ℝ) ≠ 0 := by positivity
        simp [g, extensionType, falling, Nat.descFactorial_self, hfac]
      change |∑ mu ∈ a.support, g mu| ≤ P * F at hrec
      rw [← Finset.sum_erase_add _ _ hnu, hg] at hrec
      have hlower : (∑ mu ∈ a.support.erase nu, |g mu|) ≤ P * (F * (2*P)^n) := by
        calc
          _ ≤ ∑ _mu ∈ a.support.erase nu, F * (2*P)^n := by
            apply Finset.sum_le_sum
            intro mu hm
            have ⟨hne, hsup⟩ := Finset.mem_erase.mp hm
            by_cases he : mu.card ≤ nu.card ∧ extensionType nu.card mu = (nu.rowLens : Multiset ℕ)
            · have hs : mu.card < n := by
                by_contra! hb
                have eq : mu.card = nu.card := by omega
                apply hne
                apply rowLens_injective_multiset
                simpa [extensionType, eq] using he.2
              have hle : |(a mu : ℝ)| ≤ F * (2*P)^n := (ih mu.card hs mu hsup rfl).trans
                (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hPu (by omega)) hF)
              simp only [g, if_pos he, abs_mul]
              refine (mul_le_mul_of_nonneg_left (c := (1 : ℝ)) ?_ (abs_nonneg _)).trans ?_
              · rw [abs_of_nonneg (by unfold falling; positivity)]
                exact falling_ratio_le_one _ _ he.1
              · simpa using hle
            · rw [show g mu = 0 by simp [g, he], abs_zero]
              exact mul_nonneg hF (pow_nonneg (by linarith) _)
          _ ≤ _ := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hc := Finset.card_le_card (Finset.erase_subset nu a.support)
            have hcr : ((a.support.erase nu).card : ℝ) ≤ a.support.card := by exact_mod_cast hc
            exact mul_le_mul_of_nonneg_right (hcr.trans hcount) (mul_nonneg hF (pow_nonneg (by linarith) _))
      have hpn : 1 ≤ (2*P)^n := one_le_pow₀ hPu
      calc
        |(a nu : ℝ)| = |(∑ mu ∈ a.support.erase nu, g mu) + (a nu : ℝ) -
            (∑ mu ∈ a.support.erase nu, g mu)| := by ring_nf
        _ ≤ |(∑ mu ∈ a.support.erase nu, g mu) + (a nu : ℝ)| +
            |(∑ mu ∈ a.support.erase nu, g mu)| := by
          simpa only [sub_zero, zero_sub, abs_neg] using
            (abs_sub_le ((∑ mu ∈ a.support.erase nu, g mu) + (a nu : ℝ)) 0 (∑ mu ∈ a.support.erase nu, g mu))
        _ ≤ P * F + P * (F * (2*P)^n) :=
          add_le_add hrec ((Finset.abs_sum_le_sum_abs _ _).trans hlower)
        _ ≤ F * (2*P)^(n+1) := by
          rw [pow_succ]
          nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ P) hF) (sub_nonneg.mpr hpn)]
  change _ ≤ P * (F * (2*P)^(D+1))
  calc
    _ ≤ ∑ _mu ∈ a.support, F * (2*P)^(D+1) := by
      apply Finset.sum_le_sum
      intro mu hm
      exact (hentry mu.card mu hm rfl).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hPu (by have := hS mu hm; omega)) hF)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcount (mul_nonneg hF (pow_nonneg (by linarith) _))

private lemma characterBound (L : YoungDiagram) (p : G L.card) :
    |character L p| ≤ dim L := by
  let Y := ownShape L
  let P := spechtProjection Y
  let W := spechtSpace Y
  let b := stdOrthonormalBasis ℂ W
  have htrace : (leftRegular p * P).trace =
      ∑ i, inner ℂ ((b i).val) (Matrix.toEuclideanLin (leftRegular p) ((b i).val)) := by
    let T := Matrix.toEuclideanLin (leftRegular p)
    have hP : Matrix.toEuclideanLin P = W.starProjection.toLinearMap := by
      have e : P = LinearMap.toMatrix (PiLp.basisFun 2 ℂ (G L.card)) (PiLp.basisFun 2 ℂ (G L.card))
          W.starProjection.toLinearMap := by
        ext r s
        simp [P, spechtProjection, W, LinearMap.toMatrix_apply, ket, EuclideanSpace.inner_single_left]
      rw [e, Matrix.toEuclideanLin, Matrix.toLpLin_eq_toLin, Matrix.toLin_toMatrix]
    have h₁ : (leftRegular p * P).trace = LinearMap.trace ℂ _
        (Matrix.toEuclideanLin (leftRegular p * P)) := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_eq_toLin, Matrix.trace_toLin_eq]
    rw [h₁, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    change LinearMap.trace ℂ _ (T ∘ₗ Matrix.toEuclideanLin P) = _
    rw [hP]
    change LinearMap.trace ℂ _ (T ∘ₗ (W.subtype ∘ₗ W.orthogonalProjectionOnto.toLinearMap)) = _
    rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm', LinearMap.trace_eq_sum_inner _ b]
    apply Finset.sum_congr rfl
    intro i _
    change inner ℂ (b i) (W.orthogonalProjectionOnto (T ((b i).val))) = _
    exact W.inner_orthogonalProjectionOnto_eq_of_mem_left (b i) (T ((b i).val))
  have hiso (v : EuclideanSpace ℂ (G L.card)) : ‖Matrix.toEuclideanLin (leftRegular p) v‖ = ‖v‖ := by
    have hval (g : G L.card) : Matrix.toEuclideanLin (leftRegular p) v g = v (p⁻¹ * g) := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        leftRegular, Matrix.of_apply, ite_mul, one_mul, zero_mul]
      simp only [show ∀ x : G L.card, g = p*x ↔ p⁻¹*g = x from
        fun x => inv_mul_eq_iff_eq_mul.symm, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp only [EuclideanSpace.norm_eq, hval]
    congr 1
    exact Equiv.sum_comp (Equiv.mulLeft p⁻¹) (fun g => ‖v g‖^2)
  change |((leftRegular p * P).trace).re| ≤ (Module.finrank ℂ W : ℝ)
  rw [htrace, Complex.re_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin (Module.finrank ℂ W), (1 : ℝ) := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      refine (Complex.abs_re_le_norm (inner ℂ ((b i).val)
        (Matrix.toEuclideanLin (leftRegular p) ((b i).val)))).trans ((norm_inner_le_norm _ _).trans ?_)
      rw [hiso]
      simp [← Submodule.coe_norm]
    _ = _ := by simp

private lemma sharp_bound (mu L : YoungDiagram) : |sharp mu L| ≤ (L.card : ℝ)^mu.card := by
  classical
  by_cases h : mu.card ≤ L.card
  · let Y : Partition L.card L.card := ⟨L, rfl, col_le_card L⟩
    let m := extensionType L.card mu
    have hm : m.sum = L.card := by
      unfold m extensionType
      rw [Multiset.sum_add, rowLens_total]
      simpa using Nat.add_sub_of_le h
    obtain ⟨p, hp⟩ := fullCycle_of_parts m hm (fun x hx => by
        rcases Multiset.mem_add.mp hx with hx | hx
        · exact mu.pos_of_mem_rowLens x hx
        · obtain rfl := Multiset.eq_of_mem_replicate hx
          decide)
    unfold sharp sharpParts
    rw [rowLens_total, if_pos h]
    have hp' : fullCycle p = (mu.rowLens : Multiset ℕ) + Multiset.replicate (L.card - mu.card) 1 := hp
    rw [← hp']
    have hfall : 0 ≤ falling L.card mu.card := by unfold falling; positivity
    have hdim0 : (0 : ℝ) ≤ dim L := Nat.cast_nonneg _
    rw [abs_div, abs_mul, abs_of_nonneg hfall, abs_of_nonneg hdim0]
    have hchar : |classCharacter L (fullCycle p)| ≤ dim L := by
      have hclass := classCharacter_eq (col_le_card L) p
      have hreal := congrArg Complex.re hclass
      simp only [Complex.ofReal_re] at hreal
      change classCharacter L (fullCycle p) = character L p at hreal
      rw [hreal]
      exact characterBound L p
    calc
      _ = falling L.card mu.card * (|classCharacter L (fullCycle p)| / dim L) := by ring
      _ ≤ falling L.card mu.card * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by unfold falling; positivity)
        by_cases hdim : (dim L : ℝ) = 0
        · simp [hdim]
        · exact (div_le_one (lt_of_le_of_ne hdim0 (Ne.symm hdim))).mpr hchar
      _ ≤ _ := by
        rw [mul_one, falling]
        exact_mod_cast Nat.descFactorial_le_pow L.card mu.card
  · unfold sharp sharpParts
    rw [rowLens_total, if_neg h, abs_zero]
    positivity

private lemma remainder_bound (k : ℕ) (hk : 2 ≤ k) (L : YoungDiagram) (hL : L.card ≤ k) :
    |remainder k L| ≤ (k : ℝ)^(5*k) := by
  classical
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  let S := (diagramsLE (k+1)).filter (fun mu => observableWeight mu = k+1)
  have hlead : |leading k L| ≤ ((k+2 : ℕ) : ℝ)^(k+1) * (k : ℝ)^(k+1) := by
    unfold leading
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _mu ∈ S, (k : ℝ)^(k+1) := by
        apply Finset.sum_le_sum
        intro mu hm
        have hw : mu.card + mu.colLen 0 = k+1 := (Finset.mem_filter.mp hm).2
        have hfac : 1 ≤ (multiplicityFact mu : ℝ) := by
          exact_mod_cast (Nat.pos_of_ne_zero (show multiplicityFact mu ≠ 0 by
            unfold multiplicityFact
            exact Finset.prod_ne_zero_iff.mpr (fun j _ => Nat.factorial_ne_zero (mu.rowLens.count j))))
        have hf : falling k (mu.colLen 0 - 1) ≤ (k : ℝ)^(mu.colLen 0 - 1) := by
          unfold falling
          exact_mod_cast Nat.descFactorial_le_pow k (mu.colLen 0 - 1)
        have hnon : 0 ≤ falling k (mu.colLen 0 - 1) := by unfold falling; positivity
        rw [abs_mul, abs_div, abs_of_nonneg hnon, abs_of_nonneg (by positivity)]
        calc
          _ ≤ (k : ℝ)^(mu.colLen 0 - 1) * (k : ℝ)^mu.card := by
            refine mul_le_mul ((div_le_self hnon hfac).trans hf)
              ((sharp_bound mu L).trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hL) _))
              (abs_nonneg _) (by positivity)
          _ ≤ _ := by
            rw [← pow_add]
            exact pow_le_pow_right₀ (by linarith) (by omega)
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        have h : S.card ≤ (k+2)^(k+1) :=
          (Finset.card_filter_le _ _).trans (card_diagramsLE_bound (k+1))
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
  have hM : (k : ℝ) * (2 * (k : ℝ)^k) ≤ (k : ℝ)^(k+2) := by
    rw [show k+2 = 1 + k + 1 by omega, pow_succ, pow_add, pow_one]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ (k : ℝ) * (k : ℝ)^k by positivity) (sub_nonneg.mpr hkR)]
  have hLeadPow : ((k+2 : ℕ) : ℝ)^(k+1) * (k : ℝ)^(k+1) ≤ (k : ℝ)^(3*(k+1)) := by
    rw [pow_mul]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (b := (k : ℝ)^2) (by positivity) ?_ _) (by positivity)).trans_eq ?_
    · push_cast
      nlinarith [mul_nonneg (sub_nonneg.mpr hkR) (show 0 ≤ (k : ℝ)+1 by positivity)]
    · rw [← mul_pow]
      congr 1
  unfold remainder
  refine (abs_sub_le _ 0 _).trans ?_
  simp only [sub_zero, zero_sub, abs_neg]
  have hP := (starPower_bound k k L hL).trans hM
  calc
    _ ≤ (k : ℝ)^(3*(k+1)) + (k : ℝ)^(3*(k+1)) := by
      exact add_le_add (hP.trans (pow_le_pow_right₀ (by linarith) (by omega))) (hlead.trans hLeadPow)
    _ ≤ (k : ℝ)^(3*(k+1)+1) := by
      rw [pow_succ, ← two_mul]
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ (k : ℝ)^(3*(k+1)) by positivity) (sub_nonneg.mpr hkR)]
    _ ≤ (k : ℝ)^(5*k) := pow_le_pow_right₀ (by linarith) (by omega)

private lemma exponential_coefficient_bound (k : ℕ) (hk : 2 ≤ k) :
    (((k+1 : ℕ) : ℝ)^k) * ((k : ℝ)^(5*k) * (2 * (((k+1 : ℕ) : ℝ)^k))^(k+1)) ≤
      Real.rpow 2 ((12 / Real.log 2) * k^2 * Real.log k) := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hP : (((k+1 : ℕ) : ℝ)^k) ≤ (k : ℝ)^(2*k) := by
    rw [pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr hkR) (show 0 ≤ (k : ℝ)+1 by positivity)]
  have ht : 2 * (((k+1 : ℕ) : ℝ)^k) ≤ (k : ℝ)^(2*k+1) := by
    rw [pow_succ]
    rw [mul_comm (2 : ℝ)]
    exact mul_le_mul hP hkR (by positivity) (by positivity)
  calc
    _ ≤ (k : ℝ)^(2*k) * ((k : ℝ)^(5*k) * ((k : ℝ)^(2*k+1))^(k+1)) := by
      exact mul_le_mul hP (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht _) (by positivity))
        (by positivity) (by positivity)
    _ = (k : ℝ)^(2*k + 5*k + (2*k+1)*(k+1)) := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1
      omega
    _ ≤ (k : ℝ)^(12*k^2) := by
      apply pow_le_pow_right₀ (by linarith)
      have hsq : k*k ≤ 12*k^2 := by nlinarith [Nat.zero_le (k*k)]
      have hlin : 11*k + 1 ≤ 6*k*k := by
        have h := Nat.mul_le_mul_left (6*k) hk
        have hk1 : 1 ≤ k := by omega
        nlinarith [h]
      nlinarith
    _ = _ := by
      change (k : ℝ)^(12*k^2 : ℕ) = (2 : ℝ)^((12 / Real.log 2) * (k : ℝ)^2 * Real.log k)
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (show (0 : ℝ) < k by linarith),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1
      push_cast
      field_simp [hlog2]

private lemma partition_nonempty {d : ℕ} (hd : 0 < d) (n : ℕ) : Nonempty (Partition d n) := by
  let L := YoungDiagram.ofRowLens [n] ((List.pairwise_singleton (· ≥ ·) n).sortedGE)
  have hmem (i j : ℕ) : (i, j) ∈ L ↔ i = 0 ∧ j < n := by
    rw [YoungDiagram.mem_ofRowLens]
    constructor
    · rintro ⟨hi, hj⟩
      have h : i = 0 := by simpa using hi
      subst i
      exact ⟨rfl, hj⟩
    · rintro ⟨rfl, hj⟩
      exact ⟨by simp, hj⟩
  refine ⟨⟨L, ?_, ?_⟩⟩
  · change L.cells.card = n
    rw [← Finset.card_range n]
    refine Finset.card_bij (fun c _ => c.2) ?_ ?_ ?_
    · intro c hc
      exact Finset.mem_range.mpr ((hmem c.1 c.2).mp hc).2
    · intro c hc c' hc' h
      exact Prod.ext (((hmem c.1 c.2).mp hc).1.trans ((hmem c'.1 c'.2).mp hc').1.symm) h
    · intro j hj
      exact ⟨(0, j), (hmem 0 j).mpr ⟨rfl, Finset.mem_range.mp hj⟩, rfl⟩
  · by_contra! h
    have hb : (d, 0) ∈ L := YoungDiagram.mem_iff_lt_colLen.mpr h
    exact hd.ne' ((hmem d 0).mp hb).1

open Equiv.Perm in
private def cycleIndex {n : ℕ} (p : G n) (i : Fin n) :
    p.cycleFactorsFinset ⊕ Function.fixedPoints p :=
  if hi : i ∈ p.support then
    Sum.inl ⟨p.cycleOf i, cycleOf_mem_cycleFactorsFinset_iff.mpr hi⟩
  else Sum.inr ⟨i, notMem_support.mp hi⟩

open Equiv.Perm in
private lemma cycleIndex_eq {n : ℕ} (p : G n) (i j : Fin n) :
    cycleIndex p i = cycleIndex p j ↔ p.SameCycle i j := by
  by_cases hi : i ∈ p.support <;> by_cases hj : j ∈ p.support
  · simp only [cycleIndex, dif_pos hi, dif_pos hj, Sum.inl.injEq, Subtype.mk.injEq]
    exact (sameCycle_iff_cycleOf_eq_of_mem_support hi hj).symm
  · simp only [cycleIndex, dif_pos hi, dif_neg hj, reduceCtorEq, false_iff]
    exact fun h => hj (h.mem_support_iff.mp hi)
  · simp only [cycleIndex, dif_pos hj, dif_neg hi, reduceCtorEq, false_iff]
    exact fun h => hi (h.mem_support_iff.mpr hj)
  · simp only [cycleIndex, dif_neg hi, dif_neg hj, Sum.inr.injEq, Subtype.mk.injEq]
    exact ⟨fun h => h.sameCycle p, fun h => h.eq_of_left (notMem_support.mp hi)⟩

private noncomputable def cycleRepresentative {n : ℕ} (p : G n) :
    (p.cycleFactorsFinset ⊕ Function.fixedPoints p) → Fin n := by
  intro c
  rcases c with (⟨w, hw⟩ | ⟨i, _⟩)
  · exact ((Equiv.Perm.mem_cycleFactorsFinset_iff.mp hw).1).choose
  · exact i

private lemma cycleRepresentative_spec {n : ℕ} (p : G n)
    (c : p.cycleFactorsFinset ⊕ Function.fixedPoints p) : cycleIndex p (cycleRepresentative p c) = c := by
  rcases c with (⟨w, hw⟩ | ⟨i, hi⟩)
  · let j := cycleRepresentative p (Sum.inl ⟨w, hw⟩)
    have hm : w j ≠ j := ((Equiv.Perm.mem_cycleFactorsFinset_iff.mp hw).1).choose_spec.1
    have h := Equiv.Perm.cycle_is_cycleOf (Equiv.Perm.mem_support.mpr hm) hw
    have hj : j ∈ p.support := Equiv.Perm.support_cycleOf_le p j (h ▸ Equiv.Perm.mem_support.mpr hm)
    change cycleIndex p j = Sum.inl ⟨w, hw⟩
    simp only [cycleIndex, dif_pos hj, Sum.inl.injEq, Subtype.mk.injEq]
    exact h.symm
  · have hn : i ∉ p.support := Equiv.Perm.notMem_support.mpr hi
    simp [cycleRepresentative, cycleIndex, hn]

private def wordEquiv {d n : ℕ} (p : G n) :
    {x : Fin n → Fin d // x ∘ p = x} ≃
      (p.cycleFactorsFinset ⊕ Function.fixedPoints p → Fin d) := by
  have hconst (x : {x : Fin n → Fin d // x ∘ p = x}) (i j : Fin n)
      (h : p.SameCycle i j) : x.val i = x.val j := by
    obtain ⟨m, hm⟩ := Equiv.Perm.SameCycle.exists_pow_eq p h
    have he (k : ℕ) : x.val ((p ^ k) i) = x.val i := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact (congrFun x.property ((p ^ k) i)).trans ih
    rw [← hm.2.2, he m]
  refine ⟨fun x c => x.val (cycleRepresentative p c), fun f => ⟨fun i => f (cycleIndex p i), ?_⟩, ?_, ?_⟩
  · funext i
    exact congrArg f ((cycleIndex_eq p _ _).mpr ((Equiv.Perm.SameCycle.refl p i).apply_left))
  · intro x
    apply Subtype.ext
    funext i
    exact hconst x _ _ ((cycleIndex_eq p _ _).mp (cycleRepresentative_spec p (cycleIndex p i)))
  · intro f
    funext c
    exact congrArg f (cycleRepresentative_spec p c)

private lemma trace_uniform {r n : ℕ} (p : G n) :
    (tensorPermutation r n p * piKron n (Matrix.diagonal (fun i : Fin r => (unif r i : ℂ)))).trace =
      (r : ℂ)^(fullCycle p).card * ((1 / (r : ℝ)) : ℂ)^n := by
  classical
  have hdiag :
      piKron n (Matrix.diagonal (fun i : Fin r => (unif r i : ℂ))) =
        Matrix.diagonal (fun _ : Fin n → Fin r => ((1 / (r : ℝ)) : ℂ)^n) := by
    ext x y
    by_cases hxy : x = y
    · subst y
      simp [piKron, unif]
    · rw [Matrix.diagonal_apply_ne _ hxy]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.diagonal_apply_ne _ hi)
  have hfix (x : Fin n → Fin r) : x = x ∘ p.symm ↔ x ∘ p = x := by
    constructor <;> intro h <;> funext i
    · simpa using congrFun h (p i)
    · simpa using congrFun h (p.symm i)
  rw [hdiag]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, tensorPermutation, Matrix.of_apply,
    hfix, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  rw [Finset.sum_subtype _ (p := fun x : Fin n → Fin r => x ∘ p = x) (by simp)]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 2
  rw [Fintype.card_congr (wordEquiv p), Fintype.card_fun, Fintype.card_fin]
  have hf : Fintype.card (Function.fixedPoints p) = n - p.support.card := by
    rw [Equiv.Perm.card_fixedPoints, Fintype.card_fin, Equiv.Perm.sum_cycleType]
  simp only [Fintype.card_sum, Fintype.card_coe, hf, fullCycle, Equiv.Perm.cycleType_def,
    Multiset.card_add, Multiset.card_map, Finset.card_def, Multiset.card_replicate, Nat.cast_pow]

private lemma expectation_uniform (r n : ℕ) (hr : 0 < r) (mu : YoungDiagram) :
    expect (n := n) (unif r) (sharp mu) =
      falling n mu.card * (r : ℝ)^((mu.colLen 0 : ℤ) - (mu.card : ℤ)) := by
  classical
  have hsum := rowLens_total mu
  by_cases hmn : mu.card ≤ n
  · let shapeType : Multiset ℕ := (mu.rowLens : Multiset ℕ) + Multiset.replicate (n-mu.card) 1
    have htot : shapeType.sum = n := by
      simp [shapeType, hsum, Nat.add_sub_of_le hmn]
    have hpos (x : ℕ) (hx : x ∈ shapeType) : 0 < x := by
      rcases Multiset.mem_add.mp hx with hx | hx
      · exact mu.pos_of_mem_rowLens x hx
      · obtain rfl := Multiset.eq_of_mem_replicate hx
        omega
    obtain ⟨p, hp⟩ := fullCycle_of_parts shapeType htot hpos
    let T := tensorPermutation r n p
    let R := piKron n (Matrix.diagonal (fun i : Fin r => (unif r i : ℂ)))
    have hpcast (Y : Partition r n) :
        (sharp mu Y.val : ℂ) = (falling n mu.card : ℂ) *
          spechtCharacter Y p / (Module.finrank ℂ (spechtSpace Y) : ℂ) := by
      have aux (Y : Partition r n) (w : G n) (hw : fullCycle w = shapeType) :
          (sharp mu Y.val : ℂ) = (falling n mu.card : ℂ) *
            spechtCharacter Y w / (Module.finrank ℂ (spechtSpace Y) : ℂ) := by
        have general (N : ℕ) (Z : Partition r N) (w' : G N)
            (hmN : mu.card ≤ N) (hw' : fullCycle w' = (mu.rowLens : Multiset ℕ) +
              Multiset.replicate (N - mu.card) 1) :
            (sharp mu Z.val : ℂ) = (falling N mu.card : ℂ) *
              spechtCharacter Z w' / (Module.finrank ℂ (spechtSpace Z) : ℂ) := by
          obtain ⟨L, hLN, hLr⟩ := Z
          subst N
          unfold sharp sharpParts
          change (((if (mu.rowLens : Multiset ℕ).sum ≤ L.card then _ else 0) : ℝ) : ℂ) = _
          rw [hsum, if_pos hmN, ← hw']
          push_cast
          rw [classCharacter_eq hLr w']
          rfl
        exact general n Y w hmn hw
      exact aux Y p hp
    have ht (Y : Partition r n) :
        (T * isotypicProjector Y).trace = spechtCharacter Y p *
          (Module.finrank ℂ (spechtSpace Y) : ℂ)⁻¹ * (isotypicProjector Y).trace := by
      have htrace := (KWSpectrum.Estimator.eq_2_4_projections Y).2.2.2.2.2.2.2 p
      have hid := (KWSpectrum.Estimator.eq_2_4_projections Y).2.2.2.2.2.2.2 (1 : G n)
      have hdim : (Module.finrank ℂ (spechtSpace Y) : ℂ) ≠ 0 := by
        intro hz
        apply (KWSpectrum.Estimator.eq_2_4_projections Y).1
        unfold isotypicProjector
        simp [hz]
      have hu : tensorPermutation r n (1 : G n) = 1 := by ext x y; rfl
      rw [hu, one_mul, spechtCharacter_one] at hid
      change (tensorPermutation r n p * isotypicProjector Y).trace = _
      rw [htrace, hid]
      field_simp
    have hsR : R = ((1 / (r : ℝ)) : ℂ)^n • (1 : Matrix (Fin n → Fin r) (Fin n → Fin r) ℂ) := by
      ext x y
      by_cases hxy : x = y
      · subst y
        simp [R, piKron, unif]
      · have hz : R x y = 0 := by
          obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
          exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.diagonal_apply_ne _ hi)
        simp [hz, hxy]
    obtain ⟨Y₀⟩ := partition_nonempty hr n
    have hdecomp : ∑ Y : Partition r n, isotypicProjector Y = 1 :=
      (KWSpectrum.Estimator.eq_2_4_projections Y₀).2.2.2.2.1
    have hesch : expect (n := n) (unif r) (sharp mu) =
        ((falling n mu.card : ℂ) * (T * R).trace).re := by
      unfold expect swSpectrum sw effectProb
      change (∑ Y : Partition r n, (isotypicProjector Y * R).trace.re * sharp mu Y.val) = _
      have hs : (T * R).trace = ∑ Y : Partition r n, (T * isotypicProjector Y * R).trace := by
        rw [← Matrix.trace_sum, ← Finset.sum_mul, ← Matrix.mul_sum, hdecomp, mul_one]
      rw [hs, Finset.mul_sum, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro Y _
      rw [hsR, Matrix.mul_smul, Matrix.mul_smul, mul_one, mul_one, Matrix.trace_smul,
        Matrix.trace_smul, ht, smul_eq_mul, smul_eq_mul]
      rw [show (falling n mu.card : ℂ) * (((1 / (r : ℝ)) : ℂ)^n *
          (spechtCharacter Y p * (Module.finrank ℂ (spechtSpace Y) : ℂ)⁻¹ *
            (isotypicProjector Y).trace)) =
            ((1 / (r : ℝ)) : ℂ)^n * (isotypicProjector Y).trace * (sharp mu Y.val : ℂ) by
        rw [hpcast Y, div_eq_mul_inv]; ring]
      rw [Complex.mul_re]
      simp
    rw [hesch, trace_uniform]
    have hlen : (fullCycle p).card = mu.colLen 0 + (n-mu.card) := by
      rw [hp]; simp [shapeType]
    rw [hlen]
    have hreal (j : ℕ) : (r : ℂ)^j = (((r : ℝ)^j : ℝ) : ℂ) := by push_cast; rfl
    have hd (j : ℕ) : (1 / ((r : ℝ) : ℂ))^j = (((1 / (r : ℝ))^j : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_one]
    rw [hreal, hd, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    congr 1
    have hnr : (r : ℝ) ≠ 0 := by positivity
    rw [one_div, inv_pow, ← div_eq_mul_inv, ← zpow_natCast (r : ℝ) (mu.colLen 0 + (n - mu.card)),
      ← zpow_natCast (r : ℝ) n, ← zpow_sub₀ hnr]
    congr 1
    push_cast [Nat.cast_sub hmn]
    ring
  · have hzero : falling n mu.card = 0 := by
      simp [falling, Nat.descFactorial_of_lt (Nat.lt_of_not_ge hmn)]
    rw [hzero, zero_mul]
    unfold expect sharp sharpParts
    simp_rw [hsum]
    exact Finset.sum_eq_zero (fun Y _ => by simp [Y.property.1, hmn])

private lemma moment_bound (r n : ℕ) (omega : ℝ) (hreg : RankRegime r n omega) (mu : YoungDiagram) :
    0 ≤ expect (n := n) (unif r) (sharp mu) ∧
      expect (n := n) (unif r) (sharp mu) ≤ (r : ℝ)^observableWeight mu * (1/omega^2)^mu.card := by
  obtain ⟨hr, _, _, _, hn⟩ := hreg
  have hR : (0 : ℝ) < r := by exact_mod_cast hr
  rw [expectation_uniform r n hr mu]
  refine ⟨by unfold falling; positivity, ?_⟩
  have hf : falling n mu.card ≤ (n : ℝ)^mu.card := by
    unfold falling
    exact_mod_cast Nat.descFactorial_le_pow n mu.card
  refine (mul_le_mul_of_nonneg_right hf (by positivity)).trans_eq ?_
  rw [hn, div_pow, ← pow_mul, div_mul_eq_mul_div₀, div_pow, one_pow, mul_one_div]
  rw [← zpow_natCast (r : ℝ) (2 * mu.card), ← zpow_add₀ hR.ne' _ _]
  congr 1
  rw [← zpow_natCast, observableWeight]
  push_cast
  exact congrArg (fun e : ℤ => (r : ℝ)^e) (by ring)

private lemma bot_card : (⊥ : YoungDiagram).card = 0 := by
  simp [YoungDiagram.card]

private lemma of_card_eq_zero {mu : YoungDiagram} (h : mu.card = 0) : mu = ⊥ := by
  apply YoungDiagram.ext
  have h' : mu.cells.card = 0 := h
  simpa using Finset.card_eq_zero.mp h'

private lemma bot_col : (⊥ : YoungDiagram).colLen 0 = 0 := by
  rw [YoungDiagram.colLen_eq_card]
  simp [YoungDiagram.col]

private lemma sharp_at_bot (mu : YoungDiagram) :
    sharp mu ⊥ = if mu = ⊥ then 1 else 0 := by
  classical
  by_cases hm : mu = ⊥
  · subst mu
    have hopen : Function.Surjective
        (Matrix.toEuclideanLin (QAlgorithms.Schur.youngRightOperator (ownShape (⊥ : YoungDiagram)))) := by
      have hY : QAlgorithms.Schur.youngRightOperator (ownShape (⊥ : YoungDiagram)) = 1 := by
        have : IsEmpty (Fin (⊥ : YoungDiagram).card) := by rw [bot_card]; infer_instance
        ext g h
        have hg : g = 1 := Subsingleton.elim _ _
        have hh : h = 1 := Subsingleton.elim _ _
        subst g
        subst h
        have hU : (Finset.univ : Finset (Equiv.Perm (Fin (⊥ : YoungDiagram).card))) = {1} := by
          ext p
          simp [Subsingleton.elim p (1 : Equiv.Perm (Fin (⊥ : YoungDiagram).card))]
        have hF : ({1} : Finset (Equiv.Perm (Fin (⊥ : YoungDiagram).card))).filter
            (fun x => 1 = x) = {1} := by simp
        simp [QAlgorithms.Schur.youngRightOperator, QAlgorithms.Schur.rowPermutations,
          QAlgorithms.Schur.columnPermutations, hF]
      rw [hY, Matrix.toEuclideanLin, Matrix.toLpLin_one]
      exact Function.surjective_id
    have hspace : QAlgorithms.Schur.spechtSpace (ownShape (⊥ : YoungDiagram)) = ⊤ :=
      LinearMap.range_eq_top.mpr hopen
    have hproj : QAlgorithms.Schur.spechtProjection (ownShape (⊥ : YoungDiagram)) = 1 := by
      ext g h
      simp [QAlgorithms.Schur.spechtProjection, hspace, Submodule.starProjection_top,
        QAlgorithms.ket, Matrix.one_apply, EuclideanSpace.inner_single_left]
    have hrows : (⊥ : YoungDiagram).rowLens = [] := by simp [YoungDiagram.rowLens, bot_col]
    have hχ (p : Equiv.Perm (Fin (⊥ : YoungDiagram).card)) : character ⊥ p = 1 := by
      have hP : p = 1 := by
        have : IsEmpty (Fin (⊥ : YoungDiagram).card) := by rw [bot_card]; infer_instance
        exact Subsingleton.elim _ _
      have hl : QAlgorithms.Schur.leftRegular (1 : Equiv.Perm (Fin (⊥ : YoungDiagram).card)) = 1 := by
        ext g h
        simp [QAlgorithms.Schur.leftRegular, Matrix.one_apply]
      rw [hP, character, QAlgorithms.Schur.spechtCharacter, hl, hproj, mul_one, Matrix.trace_one]
      simp [bot_card]
    have hcycle (p : Equiv.Perm (Fin (⊥ : YoungDiagram).card)) : fullCycle p = 0 := by
      have : IsEmpty (Fin (⊥ : YoungDiagram).card) := by rw [bot_card]; infer_instance
      rw [Subsingleton.elim p (1 : Equiv.Perm (Fin (⊥ : YoungDiagram).card))]
      simp [fullCycle, bot_card]
    have hclass : classCharacter ⊥ 0 = 1 := by
      simp [classCharacter, hcycle, hχ, bot_card]
    have hdim : dim ⊥ = 1 := by
      unfold dim
      rw [hspace, finrank_top, finrank_euclideanSpace, Fintype.card_perm, Fintype.card_fin, bot_card]
      rfl
    simp [sharp, sharpParts, hrows, bot_card, hclass, hdim, falling]
  · have hpos : 0 < mu.card := Nat.pos_of_ne_zero (fun h => hm (of_card_eq_zero h))
    have hsum : (mu.rowLens : Multiset ℕ).sum ≠ 0 := by
      cases hr : mu.rowLens with
      | nil =>
        have hlen : mu.colLen 0 = 0 := by simpa [hr] using (YoungDiagram.length_rowLens (μ := mu)).symm
        obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
        have hcell : (c.1, 0) ∈ mu := mu.up_left_mem le_rfl (Nat.zero_le _) hc
        have := YoungDiagram.mem_iff_lt_colLen.mp hcell
        omega
      | cons x xs =>
        have hp : 0 < x := mu.pos_of_mem_rowLens x (by simp [hr])
        simp [show x ≠ 0 from hp.ne']
    have hgt : ¬ (mu.rowLens : Multiset ℕ).sum ≤ (⊥ : YoungDiagram).card := by simpa [bot_card]
    simp only [sharp, sharpParts, hgt, hm, if_false]

private lemma remainder_at_bot (k : ℕ) : remainder k ⊥ = 0 := by
  classical
  have hlead : leading k ⊥ = 0 := by
    unfold leading
    apply Finset.sum_eq_zero
    intro mu hm
    have hweight := (Finset.mem_filter.mp hm).2
    have hne : mu ≠ ⊥ := by
      intro he
      simp [he, observableWeight, bot_card, bot_col] at hweight
    simp [sharp_at_bot, hne]
  simp [remainder, starPower, starShift, bot_col, hlead]

private lemma no_constant_in_expansion {k : ℕ} {a : YoungDiagram →₀ ℚ}
    (ha : ∀ lambda, remainder k lambda = observable a lambda) : ⊥ ∉ a.support := by
  classical
  intro hb
  have hf : (∑ mu ∈ a.support, (a mu : ℝ) * sharp mu ⊥) = (a ⊥ : ℝ) := by
    exact (Finset.sum_eq_single_of_mem ⊥ hb (fun mu _ hne => by simp [sharp_at_bot, hne])).trans
      (by simp [sharp_at_bot])
  have h := ha ⊥
  rw [remainder_at_bot k, observable, Finsupp.sum, hf] at h
  exact (Finsupp.mem_support_iff.mp hb) (by exact_mod_cast h.symm)

private lemma expect_observable {d n : ℕ} (p : Fin d → ℝ) (a : YoungDiagram →₀ ℚ) :
    expect (n := n) p (observable a) =
      ∑ mu ∈ a.support, (a mu : ℝ) * expect (n := n) p (sharp mu) := by
  unfold expect observable Finsupp.sum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro mu _
  apply Finset.sum_congr rfl
  intro lambda _
  ring

private theorem errorBound_of_expansion
    (hMoment : ∀ (r n : ℕ) (omega : ℝ), RankRegime r n omega → ∀ mu,
      0 ≤ expect (n := n) (unif r) (sharp mu) ∧
      expect (n := n) (unif r) (sharp mu) ≤ (r : ℝ)^observableWeight mu * (1/omega^2)^mu.card)
    (a : ℕ → (YoungDiagram →₀ ℚ))
    (ha : ∀ k : ℕ, 2 ≤ k →
        (∀ mu ∈ (a k).support, observableWeight mu ≤ k) ∧
        (∀ lambda, remainder k lambda = observable (a k) lambda)) :
    ErrorConstants (fun C => ∑ k ∈ Finset.Icc 2 C, ∑ mu ∈ (a k).support, |(a k mu : ℝ)|) := by
  classical
  let coeffSum (k : ℕ) : ℝ := ∑ mu ∈ (a k).support, |(a k mu : ℝ)|
  intro C hC
  have hcoeff (k : ℕ) : 0 ≤ coeffSum k := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨Finset.sum_nonneg (fun k _ => hcoeff k), ?_⟩
  intro r n omega hreg
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r from hreg.1)
  have hw : 0 < omega := by linarith [hreg.2.2.1]
  have hwSq : 1 ≤ omega^2 := by nlinarith [hreg.2.2.1, sq_nonneg (omega - 1)]
  have hsmall : (1 : ℝ) / omega^2 ≤ 1 := (div_le_one (by positivity)).mpr hwSq
  unfold errorTerm
  rw [Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  have hk2 := (Finset.mem_Icc.mp hk).1
  obtain ⟨hweight, hrep⟩ := ha k hk2
  have hzero := no_constant_in_expansion hrep
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hp : 0 < (r : ℝ)^k := pow_pos (lt_of_lt_of_le zero_lt_one hr) _
  have hden : 0 < (k : ℝ) * (r : ℝ)^k := mul_pos (lt_of_lt_of_le zero_lt_one hkR) hp
  have hbound (mu : YoungDiagram) (hm : mu ∈ (a k).support) :
      |expect (n := n) (unif r) (sharp mu)| ≤ (r : ℝ)^k / omega^2 := by
    obtain ⟨hnn, hle⟩ := hMoment r n omega hreg mu
    have hmu : 1 ≤ mu.card := Nat.pos_of_ne_zero fun h => hzero (of_card_eq_zero h ▸ hm)
    rw [abs_of_nonneg hnn]
    refine hle.trans ?_
    have hpow : (1 / omega^2)^mu.card ≤ 1 / omega^2 := by
      simpa only [pow_one] using pow_le_pow_of_le_one (by positivity : 0 ≤ 1 / omega^2) hsmall hmu
    simpa only [mul_one_div] using mul_le_mul (pow_le_pow_right₀ hr (hweight mu hm)) hpow
      (by positivity : 0 ≤ (1 / omega^2)^mu.card) (le_of_lt hp)
  have heq : expect (n := n) (unif r) (remainder k) = expect (n := n) (unif r) (observable (a k)) :=
    congrArg (expect (n := n) (unif r)) (funext hrep)
  rw [heq, expect_observable, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos hden]
  refine (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hden.le).trans ?_
  simp only [abs_mul]
  rw [Finset.sum_div, Finset.sum_div]
  apply Finset.sum_le_sum
  intro mu hm
  calc
    _ ≤ |(a k mu : ℝ)| * ((r : ℝ)^k / omega^2) / ((k : ℝ) * (r : ℝ)^k) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hbound mu hm) (abs_nonneg _)) hden.le
    _ = (|(a k mu : ℝ)| / omega^2) / k := by field_simp
    _ ≤ _ := div_le_self (by positivity) hkR

/-- Assemble a single exponential constant for the observable expansions and their error terms. -/
private theorem joint_of_expectation_and_expansion
    (hMoment : ∀ (r n : ℕ) (omega : ℝ), RankRegime r n omega → ∀ mu,
      0 ≤ expect (n := n) (unif r) (sharp mu) ∧
      expect (n := n) (unif r) (sharp mu) ≤ (r : ℝ)^observableWeight mu * (1/omega^2)^mu.card)
    (hExpansion : ∃ b₀ : ℝ, 0 < b₀ ∧
      ∀ k : ℕ, 2 ≤ k → ∃ a : YoungDiagram →₀ ℚ,
        (∀ mu ∈ a.support, observableWeight mu ≤ k) ∧
        (∀ lambda, remainder k lambda = observable a lambda) ∧
        (∑ mu ∈ a.support, |(a mu : ℝ)|) ≤ Real.rpow 2 (b₀*k^2*Real.log k)) :
    ∃ (A : ℕ → ℝ) (b : ℝ), 0 < b ∧ ErrorConstants A ∧
      (∀ C : ℕ, 2 ≤ C → A C ≤ Real.rpow 2 (b*C^2*Real.log C)) ∧
      (∀ k : ℕ, 2 ≤ k → ∃ a : YoungDiagram →₀ ℚ,
        (∀ mu ∈ a.support, observableWeight mu ≤ k) ∧
        (∀ lambda, remainder k lambda = observable a lambda) ∧
        (∑ mu ∈ a.support, |(a mu : ℝ)|) ≤ Real.rpow 2 (b*k^2*Real.log k)) := by
  classical
  obtain ⟨b₀, hb₀, hExpansion⟩ := hExpansion
  have heach (k : ℕ) : ∃ a : YoungDiagram →₀ ℚ, 2 ≤ k →
        (∀ mu ∈ a.support, observableWeight mu ≤ k) ∧
        (∀ lambda, remainder k lambda = observable a lambda) ∧
        (∑ mu ∈ a.support, |(a mu : ℝ)|) ≤ Real.rpow 2 (b₀*k^2*Real.log k) := by
    by_cases hk : 2 ≤ k
    · obtain ⟨a, ha⟩ := hExpansion k hk
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => (hk h).elim⟩
  choose a ha using heach
  let b : ℝ := b₀ + 1 / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : 0 < b := add_pos hb₀ (one_div_pos.mpr hlog2)
  let A : ℕ → ℝ := fun C => ∑ k ∈ Finset.Icc 2 C, ∑ mu ∈ (a k).support, |(a k mu : ℝ)|
  have herror : ErrorConstants A := errorBound_of_expansion hMoment a
    (fun k hk => ⟨(ha k hk).1, (ha k hk).2.1⟩)
  refine ⟨A, b, hb, herror, ?_, ?_⟩
  · intro C hC
    have hCR : (2 : ℝ) ≤ C := by exact_mod_cast hC
    have hlogC : 0 ≤ Real.log C := Real.log_nonneg (by linarith)
    have hcount : ((Finset.Icc 2 C).card : ℝ) ≤ C := by
      exact_mod_cast (show (Finset.Icc (2 : ℕ) C).card ≤ C by rw [Nat.card_Icc]; omega)
    have hbase : (C : ℝ) ≤ Real.rpow 2 ((1 / Real.log 2) * C^2 * Real.log C) := by
      change (C : ℝ) ≤ (2 : ℝ) ^ ((1 / Real.log 2) * C^2 * Real.log C)
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      conv_lhs => rw [← Real.exp_log (show (0 : ℝ) < C by linarith)]
      apply Real.exp_le_exp.mpr
      calc
        Real.log C ≤ (C : ℝ)^2 * Real.log C := by
          conv_lhs => rw [← one_mul (Real.log C)]
          exact mul_le_mul_of_nonneg_right (by nlinarith) hlogC
        _ = _ := by field_simp [hlog2.ne']
    calc
      A C ≤ ∑ _k ∈ Finset.Icc 2 C, Real.rpow 2 (b₀*C^2*Real.log C) := by
        apply Finset.sum_le_sum
        intro k hk
        obtain ⟨hk, hkC⟩ := Finset.mem_Icc.mp hk
        refine ((ha k hk).2.2).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
        have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
        have hkCR : (k : ℝ) ≤ C := by exact_mod_cast hkC
        exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hkCR 2) hb₀.le)
          (Real.log_le_log (by linarith) hkCR) (Real.log_nonneg (by linarith)) (by positivity)
      _ = ((Finset.Icc 2 C).card : ℝ) * Real.rpow 2 (b₀*C^2*Real.log C) := by simp
      _ ≤ Real.rpow 2 ((1 / Real.log 2) * C^2 * Real.log C) * Real.rpow 2 (b₀*C^2*Real.log C) :=
        mul_le_mul_of_nonneg_right (hcount.trans hbase) (Real.rpow_nonneg (by norm_num) _)
      _ = _ := by
        change (2 : ℝ) ^ ((1 / Real.log 2) * C^2 * Real.log C) *
          (2 : ℝ) ^ (b₀ * C^2 * Real.log C) = (2 : ℝ) ^ (b * C^2 * Real.log C)
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        dsimp [b]
        ring
  · intro k hk
    obtain ⟨hweight, hrep, hnorm⟩ := ha k hk
    refine ⟨a k, hweight, hrep, hnorm.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)⟩
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hb₀b : b₀ ≤ b := le_add_of_nonneg_right (one_div_nonneg.mpr hlog2.le)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb₀b (sq_nonneg _))
      (Real.log_nonneg (by linarith))

private lemma expansionBound : ∃ b₀ : ℝ, 0 < b₀ ∧
      ∀ k : ℕ, 2 ≤ k → ∃ a : YoungDiagram →₀ ℚ,
        (∀ mu ∈ a.support, observableWeight mu ≤ k) ∧
        (∀ lambda, remainder k lambda = observable a lambda) ∧
        (∑ mu ∈ a.support, |(a mu : ℝ)|) ≤ Real.rpow 2 (b₀*k^2*Real.log k) := by
  refine ⟨12 / Real.log 2, div_pos (by norm_num) (Real.log_pos (by norm_num)), ?_⟩
  intro k hk
  obtain ⟨a, ha, h⟩ := star_power_central_expansion k (by omega)
  refine ⟨a, ha, fun L => (h L).2, ?_⟩
  have hS (mu : YoungDiagram) (hm : mu ∈ a.support) : mu.card ≤ k := by
    have := ha mu hm
    unfold observableWeight at this
    omega
  exact (coefficient_bound_by_values k a (remainder k) ((k : ℝ)^(5*k)) (by positivity)
    (fun L => (h L).2.symm) hS (fun L hL => remainder_bound k hk L hL)).trans
      (exponential_coefficient_bound k hk)

end ErrorBounds

/-- A common exponent for the central-character coefficient norm and the Schur expectation error. -/
theorem solution : ∃ (A : ℕ → ℝ) (b : ℝ), 0 < b ∧ ErrorConstants A ∧
      (∀ C : ℕ, 2 ≤ C → A C ≤ Real.rpow 2 (b*C^2*Real.log C)) ∧
      (∀ k : ℕ, 2 ≤ k → ∃ a : YoungDiagram →₀ ℚ,
        (∀ mu ∈ a.support, observableWeight mu ≤ k) ∧
        (∀ lambda, remainder k lambda = observable a lambda) ∧
        (∑ mu ∈ a.support, |(a mu : ℝ)|) ≤ Real.rpow 2 (b*k^2*Real.log k)) :=
  ErrorBounds.joint_of_expectation_and_expansion ErrorBounds.moment_bound ErrorBounds.expansionBound
