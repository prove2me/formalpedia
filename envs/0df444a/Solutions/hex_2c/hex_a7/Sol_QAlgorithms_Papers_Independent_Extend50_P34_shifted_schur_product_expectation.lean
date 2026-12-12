-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P34.shifted_schur_product_expectation
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T00:53:38.707574+00:00
-- url     : https://prove2.me/submissions/8396c212-3ca9-4426-b548-521dd682a82c

import Definitions.hex_0f.hex_a7.Def_QAlgorithms_Papers_Independent_Extend50_P34
import Theorems.hex_29.hex_dd.Thm_KWSpectrum_Estimator_eq_2_4_projections

set_option maxRecDepth 1000
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open scoped BigOperators Matrix
open QAlgorithms QAlgorithms.Schur
open QAlgorithms.Papers.Independent.Extend50.P34

namespace ShiftedSchurProduct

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

private lemma fullCycle_conj {n : ℕ} (a p : G n) : fullCycle (a * p * a⁻¹) = fullCycle p := by
  simp [fullCycle, Equiv.Perm.cycleType_conj]

private lemma fullCycle_mul_comm {n : ℕ} (a b : G n) : fullCycle (a * b) = fullCycle (b * a) := by
  have h := fullCycle_conj a (b * a)
  simpa only [← mul_assoc a b a, mul_assoc (a * b), mul_inv_cancel, mul_one] using h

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

private lemma spechtCharacter_inv_re {d n : ℕ} (Y : Partition d n) (u : G n) :
    (spechtCharacter Y u⁻¹).re = (spechtCharacter Y u).re := by
  unfold spechtCharacter
  calc
    (leftRegular u⁻¹ * spechtProjection Y).trace.re =
        ((leftRegular u * spechtProjection Y)ᴴ).trace.re := by
      rw [Matrix.conjTranspose_mul, projection_adjoint, regular_adjoint, Matrix.trace_mul_comm]
    _ = _ := by rw [Matrix.trace_conjTranspose]; rfl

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

private lemma lr_one (n : ℕ) : leftRegular (1 : G n) = 1 := by
  ext i j
  simp [leftRegular, Matrix.one_apply]

private lemma lr_mul {n : ℕ} (p q : G n) : leftRegular (p * q) = leftRegular p * leftRegular q := by
  ext i j
  simp only [leftRegular, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_assoc]

private lemma tp_mul {d n : ℕ} (p q : G n) :
    tensorPermutation d n (p * q) = tensorPermutation d n p * tensorPermutation d n q := by
  ext y x
  simp only [tensorPermutation, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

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

open Equiv.Perm in
private lemma mem_groupOn_iff {n : ℕ} {S : Finset (Fin n)} {p : G n} :
    p ∈ groupOn S ↔ ∀ i, i ∉ S → p i = i := by simp [groupOn]

private def groupOnEquiv {m n : ℕ} {S : Finset (Fin n)} (e : Fin m ≃ S) :
    G m ≃ groupOn S := by
  classical
  let E (p : G m) : G n := p.extendDomain e
  refine Equiv.ofBijective (fun p => ⟨E p, mem_groupOn_iff.mpr fun i hi =>
    p.extendDomain_apply_not_subtype e hi⟩) ⟨?_, ?_⟩
  · intro p w h
    refine Equiv.ext (fun i => e.injective ?_)
    apply Subtype.ext
    simpa only [E, Equiv.Perm.extendDomain_apply_image] using
      congrArg (fun z : groupOn S => z.val (e i)) h
  · intro w
    have hfix := mem_groupOn_iff.mp w.property
    have hinv (i : Fin n) : w.val i ∈ S ↔ i ∈ S := by
      by_cases hi : i ∈ S
      · refine iff_of_true ?_ hi
        by_contra hj
        have he : w.val i = i := w.val.injective (hfix (w.val i) hj)
        exact hj (he.symm ▸ hi)
      · rw [hfix i hi]
    let v := w.val.subtypePerm hinv
    refine ⟨e.symm.permCongr v, Subtype.ext ?_⟩
    refine Equiv.ext fun i => ?_
    change (e.symm.permCongr v).extendDomain e i = w.val i
    by_cases hi : i ∈ S
    · rw [Equiv.Perm.extendDomain_apply_subtype _ _ hi]
      simp [Equiv.permCongr_apply, v]
    · exact (Equiv.Perm.extendDomain_apply_not_subtype _ _ hi).trans (hfix _ hi).symm

private lemma restricted_extend {m n : ℕ} {S : Finset (Fin n)} (e : Fin m ≃ S) (p : G m) :
    restrictedCycle S (p.extendDomain e) = fullCycle p := by
  have hS : S.card = m := by simpa using (Fintype.card_congr e).symm
  simp [restrictedCycle, fullCycle, hS]

private lemma fullCycle_extend {m n : ℕ} {S : Finset (Fin n)} (e : Fin m ≃ S) (p : G m) :
    fullCycle (p.extendDomain e) = fullCycle p + Multiset.replicate (n - m) 1 := by
  have hmn : m ≤ n := by simpa using Fintype.card_le_of_embedding (e.toEmbedding.trans (Function.Embedding.subtype fun x => x ∈ S))
  have hcard : p.support.card ≤ m := by simpa using Finset.card_le_univ p.support
  simp only [fullCycle, Equiv.Perm.cycleType_extendDomain, Equiv.Perm.card_support_extend_domain,
    add_assoc, ← Multiset.replicate_add]
  congr 2
  omega

private lemma fullCycle_sum {n : ℕ} (p : G n) : (fullCycle p).sum = n := by
  have hcard : p.support.card ≤ n := by simpa using Finset.card_le_univ p.support
  simp [fullCycle, Equiv.Perm.sum_cycleType, hcard]

private def weightedPermutations {n : ℕ} (mu : YoungDiagram) (S : Finset (Fin n)) (p : G n) : ℂ :=
  if p ∈ groupOn S then (classCharacter mu (restrictedCycle S p) : ℂ) else 0

private def shiftedCoefficients (n : ℕ) (mu : YoungDiagram) (p : G n) : ℂ :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard mu.card, weightedPermutations mu S p

private lemma groupOn_map {m n : ℕ} {S : Finset (Fin m)} (e : Fin m ≃ Fin n) (p : G m) :
    e.permCongr p ∈ groupOn (S.map e.toEmbedding) ↔ p ∈ groupOn S := by
  simp only [mem_groupOn_iff, Finset.mem_map, Equiv.toEmbedding_apply, Equiv.permCongr_apply]
  constructor
  · intro h i hi
    have h' := h (e i) (by simpa using hi)
    simpa using h'
  · intro h i hi
    rw [h (e.symm i) (fun he => hi ⟨e.symm i, he, e.apply_symm_apply _⟩), e.apply_symm_apply]

private lemma weighted_conj {n : ℕ} (mu : YoungDiagram) (S : Finset (Fin n)) (a p : G n) :
    weightedPermutations mu (S.map a.toEmbedding) (a * p * a⁻¹) = weightedPermutations mu S p := by
  simp only [weightedPermutations, ← Equiv.permCongr_eq_mul a p, groupOn_map]
  rw [Equiv.permCongr_eq_mul]
  simp [restrictedCycle, Equiv.Perm.cycleType_conj]

private lemma shiftedCoefficients_class {n : ℕ} (mu : YoungDiagram) (p w : G n) :
    shiftedCoefficients n mu (p * w) = shiftedCoefficients n mu (w * p) := by
  have h : p * w = p * (w * p) * p⁻¹ := by group
  conv_lhs => rw [h]
  unfold shiftedCoefficients
  refine (Finset.sum_equiv p.symm.finsetCongr ?_ ?_).trans rfl
  · intro S
    simp [Finset.mem_powersetCard]
  · intro S _
    have hc := weighted_conj mu (p.symm.finsetCongr S) p (w * p)
    change weightedPermutations mu (p.finsetCongr (p.symm.finsetCongr S)) _ = _ at hc
    simpa only [← Equiv.finsetCongr_symm, Equiv.apply_symm_apply] using hc

private lemma sum_groupOn {A : Type*} [AddCommMonoid A] {m n : ℕ} {S : Finset (Fin n)}
    (e : Fin m ≃ S) (f : G n → A) :
    (∑ p ∈ groupOn S, f p) = ∑ p : G m, f (p.extendDomain e) := by
  rw [← Finset.sum_coe_sort]
  exact (Equiv.sum_comp (groupOnEquiv e) (fun p : groupOn S => f p.val)).symm

private lemma sum_shiftedCoefficients {d n : ℕ} (mu : YoungDiagram) (Y : Partition d n) :
    (∑ p : G n, shiftedCoefficients n mu p * spechtCharacter Y p) /
      (Module.finrank ℂ (spechtSpace Y) : ℂ) = (shiftedSchur mu Y.val : ℂ) := by
  obtain ⟨L, hLn, hLd⟩ := Y
  subst n
  let Y : Partition d L.card := ⟨L, rfl, hLd⟩
  let Sset := (Finset.univ : Finset (Fin L.card)).powersetCard mu.card
  have hcoeff :
      (∑ p : G L.card, shiftedCoefficients L.card mu p * spechtCharacter Y p) =
        ∑ S ∈ Sset, ∑ p ∈ groupOn S, (classCharacter mu (restrictedCycle S p) : ℂ) * spechtCharacter Y p := by
    simp only [shiftedCoefficients, Sset, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro S _
    simp [weightedPermutations, ite_mul, ← Finset.sum_filter, groupOn]
  have hsum : ∀ p : G mu.card, (fullCycle p).sum = mu.card := fullCycle_sum
  by_cases hh : mu.card ≤ L.card
  · let f : G mu.card → ℂ := fun p => (character mu p : ℂ) *
      (classCharacter L (fullCycle p + Multiset.replicate (L.card - mu.card) 1) : ℂ)
    have hS (S : Finset (Fin L.card)) (hS : S ∈ Sset) :
        (∑ p ∈ groupOn S, (classCharacter mu (restrictedCycle S p) : ℂ) * spechtCharacter Y p) =
          ∑ p : G mu.card, f p := by
      have hcard := (Finset.mem_powersetCard.mp hS).2
      let e : Fin mu.card ≃ S := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
      rw [sum_groupOn e]
      apply Finset.sum_congr rfl
      intro p _
      rw [restricted_extend e, ← classCharacter_eq hLd, fullCycle_extend e, classCharacter_eq le_rfl]
      dsimp only [f]
      rw [character, specht_real]
      rfl
    change _ / _ = (shiftedSchur mu L : ℂ)
    rw [hcoeff, Finset.sum_congr rfl hS, Finset.sum_const, nsmul_eq_mul]
    simp only [Sset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hsize := congrArg (fun z : ℕ => (z : ℂ)) (Nat.descFactorial_eq_factorial_mul_choose L.card mu.card)
    simp only [Nat.cast_mul] at hsize
    have hfun (p : G mu.card) : (character mu p * sharpParts (fullCycle p) L : ℝ) =
        character mu p * (falling L.card mu.card *
          classCharacter L (fullCycle p + Multiset.replicate (L.card - mu.card) 1) / dim L) := by
      simp [sharpParts, hsum, hh]
    unfold shiftedSchur
    rw [Finset.sum_congr rfl (fun p _ => hfun p)]
    push_cast
    have hsize' : ((falling L.card mu.card : ℝ) : ℂ) =
        (mu.card.factorial : ℂ) * (L.card.choose mu.card : ℂ) := by
      simpa [falling] using hsize
    have hterm (p : G mu.card) :
        (character mu p : ℂ) * ((falling L.card mu.card : ℝ) : ℂ) *
          (classCharacter L (fullCycle p + Multiset.replicate (L.card - mu.card) 1) : ℂ) /
          (dim L : ℂ) = (mu.card.factorial : ℂ) * (L.card.choose mu.card : ℂ) * f p / (dim L : ℂ) := by
      rw [hsize']
      dsimp [f]
      ring
    have hm : (mu.card.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hD : (dim L : ℂ) ≠ 0 := by exact_mod_cast specht_finrank_ne_zero (ownShape L)
    have heq : Module.finrank ℂ (spechtSpace Y) = dim L := rfl
    rw [heq]
    simp_rw [← mul_div_assoc, ← mul_assoc, hterm, ← Finset.sum_div, ← Finset.mul_sum]
    field_simp
  · have hz : Sset = ∅ := by
      apply Finset.card_eq_zero.mp
      simp [Sset, Nat.choose_eq_zero_of_lt (lt_of_not_ge hh)]
    change _ / _ = (shiftedSchur mu L : ℂ)
    rw [hcoeff, hz]
    simp [shiftedSchur, sharpParts, hsum, hh]

private lemma shifted_action {d n : ℕ} (mu : YoungDiagram) (Y : Partition d n) :
    tensorSum (shiftedCoefficients n mu) * isotypicProjector Y =
      (shiftedSchur mu Y.val : ℂ) • isotypicProjector Y := by
  rw [tensorSum_scalar Y _ (shiftedCoefficients_class mu),
    scalar_value Y _ (shiftedCoefficients_class mu), sum_shiftedCoefficients]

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

private abbrev Kron {d : ℕ} (n : ℕ) (q : Fin d → ℝ) :=
  piKron n (Matrix.diagonal fun i => (q i : ℂ))

private lemma trace_shifted_action {d n : ℕ} (hd : 0 < d) (q : Fin d → ℝ) (mu nu : YoungDiagram) :
    expect (n := n) q (fun L => shiftedSchur mu L * shiftedSchur nu L) =
      (tensorSum (d := d) (shiftedCoefficients n mu) *
        tensorSum (shiftedCoefficients n nu) * Kron n q).trace.re := by
  obtain ⟨Y₀⟩ := partition_nonempty hd n
  let A := tensorSum (d := d) (shiftedCoefficients n mu)
  let B := tensorSum (d := d) (shiftedCoefficients n nu)
  let P := @isotypicProjector d n
  have hprod (Y : Partition d n) : A * (B * P Y) =
      ((shiftedSchur mu Y.val * shiftedSchur nu Y.val : ℝ) : ℂ) • P Y := by
    change tensorSum (shiftedCoefficients n mu) * (tensorSum (shiftedCoefficients n nu) * P Y) = _
    rw [shifted_action, Matrix.mul_smul, shifted_action, smul_smul, Complex.ofReal_mul, mul_comm]
  have hsum : A * B = ∑ Y : Partition d n, A * (B * P Y) := by
    rw [← Matrix.mul_sum, ← Matrix.mul_sum, (KWSpectrum.Estimator.eq_2_4_projections Y₀).2.2.2.2.1, mul_one]
  change _ = (A * B * Kron n q).trace.re
  rw [hsum]
  simp only [hprod, Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
    Complex.re_sum, smul_eq_mul, Complex.re_ofReal_mul, expect, swSpectrum, sw, effectProb, P]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]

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

open Equiv.Perm in
private lemma card_cycleIndex_fiber {n : ℕ} (p : G n)
    (c : p.cycleFactorsFinset ⊕ Function.fixedPoints p) :
    Fintype.card {i // cycleIndex p i = c} =
      match c with
      | Sum.inl w => w.val.support.card
      | Sum.inr _ => 1 := by
  rcases c with (⟨w, hw⟩ | ⟨i, hi⟩)
  · let c : p.cycleFactorsFinset ⊕ Function.fixedPoints p := Sum.inl ⟨w, hw⟩
    let j := cycleRepresentative p c
    have hm : w j ≠ j := (mem_cycleFactorsFinset_iff.mp hw).1.choose_spec.1
    have h := cycle_is_cycleOf (mem_support.mpr hm) hw
    have hj : j ∈ p.support := support_cycleOf_le p j (h ▸ mem_support.mpr hm)
    let e : {i // cycleIndex p i = c} ≃ w.support :=
      Equiv.subtypeEquivRight fun i => by
        have hjc : cycleIndex p j = c := cycleRepresentative_spec p c
        rw [← hjc, cycleIndex_eq, h, mem_support_cycleOf_iff' (mem_support.mp hj)]
        exact sameCycle_comm
    exact (Fintype.card_congr e).trans (Fintype.card_coe _)
  · let c : p.cycleFactorsFinset ⊕ Function.fixedPoints p := Sum.inr ⟨i, hi⟩
    let e : {j // cycleIndex p j = c} ≃ {j : Fin n // j = i} :=
      Equiv.subtypeEquivRight fun j => by
        have h := cycleRepresentative_spec p c
        change cycleIndex p i = c at h
        rw [← h, cycleIndex_eq]
        exact ⟨fun h => h.eq_of_right hi, fun h => h.sameCycle p⟩
    rw [Fintype.card_congr e]
    simp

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

/-- The weighted trace on tensor words factors over the cycles. -/
private lemma tensor_trace_power {d n : ℕ} (q : Fin d → ℝ) (p : G n) :
    (tensorPermutation d n p * Kron n q).trace = (powerParts (fullCycle p) q : ℂ) := by
  classical
  let W (x : Fin n → Fin d) : ℝ := ∏ i, q (x i)
  have hdiag : Kron n q = Matrix.diagonal (fun x => (W x : ℂ)) := by
    ext x y
    by_cases hxy : x = y
    · subst y
      simp [Kron, piKron, W]
    · rw [Matrix.diagonal_apply_ne _ hxy]
      have h : ∃ i, x i ≠ y i := Function.ne_iff.mp hxy
      obtain ⟨i, hi⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.diagonal_apply_ne _ hi)
  have hfix (x : Fin n → Fin d) : x = x ∘ p.symm ↔ x ∘ p = x := by
    constructor <;> intro h <;> funext i
    · simpa using congrFun h (p i)
    · simpa using congrFun h (p.symm i)
  rw [hdiag]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, tensorPermutation, Matrix.of_apply,
    hfix, ite_mul, one_mul, zero_mul, ← Finset.sum_filter, ← Complex.ofReal_sum]
  congr 1
  rw [Finset.sum_subtype _ (p := fun x : Fin n → Fin d => x ∘ p = x) (by simp) W,
    ← (Equiv.sum_comp (wordEquiv (d := d) p).symm)]
  let C := p.cycleFactorsFinset ⊕ Function.fixedPoints p
  let size (c : C) : ℕ := match c with | Sum.inl w => w.val.support.card | Sum.inr _ => 1
  change (∑ f : C → Fin d, ∏ i, q (f (cycleIndex p i))) = _
  have hprod (f : C → Fin d) := Fintype.prod_fiberwise' (cycleIndex p) (fun c => q (f c))
  simp only [Finset.prod_const, Finset.card_univ, card_cycleIndex_fiber] at hprod
  simp_rw [← hprod]
  change (∑ f : C → Fin d, ∏ c, q (f c) ^ size c) = _
  rw [← Fintype.prod_sum (fun (c : C) (i : Fin d) => q i ^ size c)]
  unfold powerParts fullCycle
  simp only [Equiv.Perm.cycleType_def, Multiset.map_add, Multiset.prod_add, Multiset.map_map,
    Multiset.map_replicate, Multiset.prod_replicate]
  rw [Fintype.prod_sum_type]
  congr 1
  · change (∏ w : p.cycleFactorsFinset, ∑ i, q i ^ w.val.support.card) = _
    exact Finset.prod_coe_sort p.cycleFactorsFinset (fun w : G n => ∑ i, q i ^ w.support.card)
  · have hf : Fintype.card (Function.fixedPoints p) = n - p.support.card := by
      rw [Equiv.Perm.card_fixedPoints, Fintype.card_fin, Equiv.Perm.sum_cycleType]
    simp only [size, pow_one, Finset.prod_const, Finset.card_univ, hf]

private def pairWeight {d n : ℕ} (q : Fin d → ℝ) (mu nu : YoungDiagram)
    (S T : Finset (Fin n)) : ℝ :=
  ∑ p ∈ groupOn S, ∑ w ∈ groupOn T, classCharacter mu (restrictedCycle S p) *
    classCharacter nu (restrictedCycle T w) * powerParts (fullCycle (p * w)) q

private lemma trace_pairWeight {d n : ℕ} (q : Fin d → ℝ) (mu nu : YoungDiagram) :
    (tensorSum (d := d) (shiftedCoefficients n mu) *
        tensorSum (shiftedCoefficients n nu) * Kron n q).trace.re =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard mu.card,
        ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard nu.card, pairWeight q mu nu S T := by
  let A (l : YoungDiagram) (s : Finset (Fin n)) : Matrix _ _ ℂ :=
    ∑ p ∈ groupOn s, (classCharacter l (restrictedCycle s p) : ℂ) • tensorPermutation d n p
  have ht (l : YoungDiagram) : tensorSum (d := d) (shiftedCoefficients n l) =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard l.card, A l s := by
    simp only [tensorSum, shiftedCoefficients, Finset.sum_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    simp only [weightedPermutations, A, ite_smul, zero_smul]
    rw [← Finset.sum_filter]
    apply Finset.sum_congr
    · ext p
      simp
    · simp
  have hterm (S T : Finset (Fin n)) : (A mu S * A nu T * Kron n q).trace.re = pairWeight q mu nu S T := by
    simp only [A, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum,
      smul_smul, ← tp_mul, Matrix.trace_sum, Matrix.trace_smul, tensor_trace_power,
      smul_eq_mul, ← Complex.ofReal_mul, Complex.re_sum, Complex.ofReal_re]
    unfold pairWeight
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun w _ => ?_))
    ring
  rw [ht mu, ht nu]
  simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, hterm]
  rw [Finset.sum_comm]

private def intoSupport {m n : ℕ} {U : Finset (Fin n)} (e : Fin m ≃ U) : Fin m ↪ Fin n :=
  e.toEmbedding.trans (Function.Embedding.subtype fun i => i ∈ U)

private lemma map_intoSupport_univ {m n : ℕ} {U : Finset (Fin n)} (e : Fin m ≃ U) :
    Finset.univ.map (intoSupport e) = U := by
  ext i
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, h⟩ => h ▸ (e j).property, fun hi =>
    ⟨e.symm ⟨i, hi⟩, congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)⟩⟩

private lemma groupOn_extend {m n : ℕ} {U : Finset (Fin n)} (e : Fin m ≃ U)
    (R : Finset (Fin m)) (p : G m) : p.extendDomain e ∈ groupOn (R.map (intoSupport e)) ↔
      p ∈ groupOn R := by
  simp only [mem_groupOn_iff, Finset.mem_map]
  constructor
  · intro h i hi
    have hn : ¬∃ j ∈ R, intoSupport e j = (e i).val := by
      rintro ⟨j, hj, he⟩
      exact hi (intoSupport e |>.injective he ▸ hj)
    have hh := h (e i).val hn
    rw [Equiv.Perm.extendDomain_apply_image] at hh
    exact e.injective (Subtype.ext hh)
  · intro h i hi
    by_cases hm : i ∈ U
    · obtain ⟨j, rfl⟩ : ∃ j : Fin m, (e j).val = i :=
        ⟨e.symm ⟨i, hm⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
      rw [Equiv.Perm.extendDomain_apply_image, h j fun hj => hi ⟨j, hj, rfl⟩]
    · exact p.extendDomain_apply_not_subtype e hm

private lemma sum_groupOn_extend {A : Type*} [AddCommMonoid A] {m n : ℕ} {U : Finset (Fin n)}
    (e : Fin m ≃ U) (R : Finset (Fin m)) (f : G n → A) :
    (∑ p ∈ groupOn (R.map (intoSupport e)), f p) = ∑ p ∈ groupOn R, f (p.extendDomain e) := by
  let S := groupOn (R.map (intoSupport e))
  have hS : S ⊆ groupOn U := by
    intro p hp
    apply mem_groupOn_iff.mpr
    intro i hi
    exact mem_groupOn_iff.mp hp i (fun hm => hi (by
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hm
      exact (e j).property))
  have heq : (groupOn U).filter (fun p => p ∈ S) = S :=
    Finset.ext fun p => by
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun hp => ⟨hS hp, hp⟩⟩
  change ∑ p ∈ S, f p = _
  rw [← heq, Finset.sum_filter, sum_groupOn e]
  simp only [S, groupOn_extend, ← Finset.sum_filter, Finset.filter_mem_eq_of_subset (Finset.subset_univ _)]

private lemma powerParts_extra {d : ℕ} (q : Fin d → ℝ) (hq : Learning.IsDistribution q)
    (p : Multiset ℕ) (j : ℕ) : powerParts (p + Multiset.replicate j 1) q = powerParts p q := by
  simp [powerParts, Multiset.map_add, Multiset.map_replicate, Multiset.prod_replicate, hq.2]

private lemma pairWeight_extend {d m n : ℕ} (q : Fin d → ℝ) (hq : Learning.IsDistribution q)
    (mu nu : YoungDiagram) {U : Finset (Fin n)} (e : Fin m ≃ U) (R S : Finset (Fin m)) :
    pairWeight q mu nu (R.map (intoSupport e)) (S.map (intoSupport e)) = pairWeight q mu nu R S := by
  unfold pairWeight
  rw [sum_groupOn_extend e]
  apply Finset.sum_congr rfl
  intro p _
  rw [sum_groupOn_extend e]
  apply Finset.sum_congr rfl
  intro w _
  simp only [restrictedCycle, Finset.card_map, Equiv.Perm.cycleType_extendDomain,
    Equiv.Perm.card_support_extend_domain, Equiv.Perm.extendDomain_mul, fullCycle_extend,
    powerParts_extra q hq]

private lemma sum_groupOn_congr {A : Type*} [AddCommMonoid A] {n : ℕ}
    (e : G n) (R : Finset (Fin n)) (f : G n → A) :
    (∑ p ∈ groupOn (R.map e.toEmbedding), f p) = ∑ p ∈ groupOn R, f (e.permCongr p) := by
  exact (Finset.sum_equiv e.permCongr (fun p => (groupOn_map e p).symm) (fun _ _ => rfl)).symm

private lemma pairWeight_conj {d n : ℕ} (q : Fin d → ℝ) (mu nu : YoungDiagram)
    (e : G n) (R S : Finset (Fin n)) :
    pairWeight q mu nu (R.map e.toEmbedding) (S.map e.toEmbedding) = pairWeight q mu nu R S := by
  unfold pairWeight
  rw [sum_groupOn_congr]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [sum_groupOn_congr]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hc (U : Finset (Fin n)) (s : G n) :
      restrictedCycle (U.map e.toEmbedding) (e.permCongr s) = restrictedCycle U s := by
    rw [Equiv.permCongr_eq_mul]
    simp [restrictedCycle, Equiv.Perm.cycleType_conj]
  rw [hc, hc, Equiv.permCongr_eq_mul, Equiv.permCongr_eq_mul]
  have hh : e * p * e⁻¹ * (e * w * e⁻¹) = e * (p * w) * e⁻¹ := by group
  rw [hh, fullCycle_conj]

/-- A permutation carrying the three Venn regions of one covering pair to the other. -/
private lemma relabel_pair {n : ℕ} {A B C D : Finset (Fin n)}
    (hA : A.card = C.card) (hB : B.card = D.card) (hAB : A ∪ B = Finset.univ)
    (hCD : C ∪ D = Finset.univ) :
    ∃ e : G n, A.map e.toEmbedding = C ∧ B.map e.toEmbedding = D := by
  have hinter : (A ∩ B).card = (C ∩ D).card := by
    have h₁ := Finset.card_union_add_card_inter A B
    have h₂ := Finset.card_union_add_card_inter C D
    rw [hAB, hA, hB] at h₁
    rw [hCD] at h₂
    omega
  have hdiff : (A \ B).card = (C \ D).card := by
    have hs (X Y : Finset (Fin n)) : X \ Y = X \ (X ∩ Y) := by ext i; simp
    rw [hs A B, hs C D, Finset.card_sdiff_of_subset Finset.inter_subset_left,
      Finset.card_sdiff_of_subset Finset.inter_subset_left, hA, hinter]
  have hcompl : Aᶜ.card = Cᶜ.card := by rw [Finset.card_compl, Finset.card_compl, hA]
  let eA := Finset.equivOfCardEq hinter
  let eB := Finset.equivOfCardEq hdiff
  let eC := Finset.equivOfCardEq hcompl
  let E (S T : Finset (Fin n)) : (S ∩ T : Finset (Fin n)) ⊕ (S \ T : Finset (Fin n)) ≃ S := by
    refine (Equiv.sumCongr ?_ ?_).trans (Equiv.sumCompl (fun i : S => i.val ∈ T))
    · exact ⟨fun i => ⟨⟨i, (Finset.mem_inter.mp i.property).1⟩, (Finset.mem_inter.mp i.property).2⟩,
        fun i => ⟨i.val, Finset.mem_inter.mpr ⟨i.val.property, i.property⟩⟩,
        fun _ => rfl, fun _ => rfl⟩
    · exact ⟨fun i => ⟨⟨i, (Finset.mem_sdiff.mp i.property).1⟩, (Finset.mem_sdiff.mp i.property).2⟩,
        fun i => ⟨i.val, Finset.mem_sdiff.mpr ⟨i.val.property, i.property⟩⟩,
        fun _ => rfl, fun _ => rfl⟩
  let F (S : Finset (Fin n)) : S ⊕ (Sᶜ : Finset (Fin n)) ≃ Fin n :=
    (Equiv.sumCongr (Equiv.refl S) (Equiv.subtypeEquivRight (fun i => Finset.mem_compl))).trans
      (Equiv.sumCompl (fun i => i ∈ S))
  let e := (F A).symm.trans ((Equiv.sumCongr
    ((E A B).symm.trans ((Equiv.sumCongr eA eB).trans (E C D))) eC).trans (F C))
  have h₁ (i : (A ∩ B : Finset (Fin n))) : e i.val = (eA i).val := by
    have hleft : F A (Sum.inl (E A B (Sum.inl i))) = i.val := rfl
    conv_lhs => rw [← hleft]
    change F C (Equiv.sumCongr _ _ ((F A).symm (F A (Sum.inl (E A B (Sum.inl i)))))) = _
    rw [Equiv.symm_apply_apply]
    change F C (Sum.inl (E C D (Equiv.sumCongr eA eB ((E A B).symm (E A B (Sum.inl i)))))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have h₂ (i : (A \ B : Finset (Fin n))) : e i.val = (eB i).val := by
    have hleft : F A (Sum.inl (E A B (Sum.inr i))) = i.val := rfl
    conv_lhs => rw [← hleft]
    change F C (Equiv.sumCongr _ _ ((F A).symm (F A (Sum.inl (E A B (Sum.inr i)))))) = _
    rw [Equiv.symm_apply_apply]
    change F C (Sum.inl (E C D (Equiv.sumCongr eA eB ((E A B).symm (E A B (Sum.inr i)))))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have h₃ (i : (Aᶜ : Finset (Fin n))) : e i.val = (eC i).val := by
    have hleft : F A (Sum.inr i) = i.val := rfl
    conv_lhs => rw [← hleft]
    change F C (Equiv.sumCongr _ _ ((F A).symm (F A (Sum.inr i)))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hmem (i : Fin n) : (i ∈ A ↔ e i ∈ C) ∧ (i ∈ B ↔ e i ∈ D) := by
    by_cases hi : i ∈ A
    · by_cases hj : i ∈ B
      · obtain ⟨hc, hd⟩ := Finset.mem_inter.mp (eA ⟨i, Finset.mem_inter.mpr ⟨hi, hj⟩⟩).property
        rw [← h₁] at hc hd
        exact ⟨iff_of_true hi hc, iff_of_true hj hd⟩
      · obtain ⟨hc, hd⟩ := Finset.mem_sdiff.mp (eB ⟨i, Finset.mem_sdiff.mpr ⟨hi, hj⟩⟩).property
        rw [← h₂] at hc hd
        exact ⟨iff_of_true hi hc, iff_of_false hj hd⟩
    · have hj : i ∈ B := by
        have h : i ∈ A ∪ B := hAB ▸ Finset.mem_univ i
        exact (Finset.mem_union.mp h).resolve_left hi
      have hc := Finset.mem_compl.mp (eC ⟨i, Finset.mem_compl.mpr hi⟩).property
      rw [← h₃] at hc
      have hd : e i ∈ D := by
        have h : e i ∈ C ∪ D := hCD ▸ Finset.mem_univ (e i)
        exact (Finset.mem_union.mp h).resolve_left hc
      exact ⟨iff_of_false hi hc, iff_of_true hj hd⟩
  refine ⟨e, ?_, ?_⟩
  · apply Finset.ext
    intro i
    rw [Finset.mem_map]
    exact ⟨fun ⟨j, hj, he⟩ => he ▸ (hmem j).1.mp hj,
      fun hi => ⟨e.symm i, (hmem (e.symm i)).1.mpr (by simpa using hi), e.apply_symm_apply _⟩⟩
  · apply Finset.ext
    intro i
    rw [Finset.mem_map]
    exact ⟨fun ⟨j, hj, he⟩ => he ▸ (hmem j).2.mp hj,
      fun hi => ⟨e.symm i, (hmem (e.symm i)).2.mpr (by simpa using hi), e.apply_symm_apply _⟩⟩

private def supportPairs (n a b : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard a).product (Finset.univ.powersetCard b)

private def pairUnion {n : ℕ} (P : Finset (Fin n) × Finset (Fin n)) := P.1 ∪ P.2

private def coverPairs {n : ℕ} (a b : ℕ) (U : Finset (Fin n)) :=
  (supportPairs n a b).filter (fun P => pairUnion P = U)

private lemma mem_coverPairs {n a b : ℕ} {U S T : Finset (Fin n)} :
    (S, T) ∈ coverPairs a b U ↔ S.card = a ∧ T.card = b ∧ S ∪ T = U := by
  simp [coverPairs, supportPairs, pairUnion, Finset.mem_powersetCard, and_assoc]

private lemma union_range {n a b : ℕ} {S T : Finset (Fin n)}
    (hS : S.card = a) (hT : T.card = b) : (S ∪ T).card ∈ Finset.Icc (max a b) (a+b) := by
  rw [Finset.mem_Icc, max_le_iff, ← hS, ← hT]
  exact ⟨⟨Finset.card_le_card Finset.subset_union_left, Finset.card_le_card Finset.subset_union_right⟩,
    Finset.card_union_le _ _⟩

/-- Once the first support is chosen, the second contains its complement in the union.
The only remaining choice is their intersection inside the first support. -/
private lemma card_coverPairs {n a b : ℕ} (U : Finset (Fin n)) (ha : a ≤ U.card) (hb : b ≤ U.card)
    (hab : U.card ≤ a + b) :
    (coverPairs a b U).card = U.card.choose a * a.choose (a+b-U.card) := by
  let K := a+b-U.card
  have hmap : ∀ P ∈ coverPairs a b U, P.1 ∈ U.powersetCard a := by
    rintro ⟨S,T⟩ hp
    obtain ⟨hS, _, hU⟩ := mem_coverPairs.mp hp
    exact Finset.mem_powersetCard.mpr ⟨hU ▸ Finset.subset_union_left, hS⟩
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  have hcount (S : Finset (Fin n)) (hS : S ∈ U.powersetCard a) :
      ((coverPairs a b U).filter (fun P => P.1 = S)).card = (S.powersetCard K).card := by
    obtain ⟨hsU, hsA⟩ := Finset.mem_powersetCard.mp hS
    let mk (Z : Finset (Fin n)) := (S, (U \ S) ∪ Z)
    symm
    refine Finset.card_bij (fun Z _ => mk Z) ?_ ?_ ?_
    · intro Z hZ
      obtain ⟨hzS, hzK⟩ := Finset.mem_powersetCard.mp hZ
      have hd : Disjoint (U \ S) Z := by
        rw [Finset.disjoint_left]
        intro i hi hz
        exact (Finset.mem_sdiff.mp hi).2 (hzS hz)
      have ht : ((U \ S) ∪ Z).card = b := by
        rw [Finset.card_union_of_disjoint hd, Finset.card_sdiff_of_subset hsU, hsA, hzK]
        dsimp [K]
        omega
      have hU : S ∪ ((U \ S) ∪ Z) = U := by
        rw [← Finset.union_assoc, Finset.union_sdiff_of_subset hsU, Finset.union_eq_left.mpr (hzS.trans hsU)]
      exact Finset.mem_filter.mpr ⟨mem_coverPairs.mpr ⟨hsA, ht, hU⟩, rfl⟩
    · intro Z hZ Z' hZ' he
      have hrec (X : Finset (Fin n)) (hX : X ∈ S.powersetCard K) : (mk X).2 ∩ S = X := by
        have hXS := (Finset.mem_powersetCard.mp hX).1
        ext i
        simp only [mk, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
        exact ⟨fun ⟨h, hs⟩ => h.resolve_left (fun h => h.2 hs), fun h => ⟨Or.inr h, hXS h⟩⟩
      rw [← hrec Z hZ, ← hrec Z' hZ', he]
    · rintro ⟨S',T⟩ hP
      obtain ⟨hcover, he⟩ := Finset.mem_filter.mp hP
      change S' = S at he
      subst S'
      obtain ⟨_, ht, hU⟩ := mem_coverPairs.mp hcover
      refine ⟨S ∩ T, Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, ?_⟩, ?_⟩
      · have hcard := Finset.card_union_add_card_inter S T
        rw [hsA, ht, hU] at hcard
        dsimp [K]
        omega
      · refine Prod.ext (x := mk (S ∩ T)) (y := (S, T)) rfl ?_
        change (U \ S) ∪ (S ∩ T) = T
        rw [← hU, Finset.union_sdiff_left, Finset.inter_comm S T, Finset.sdiff_union_inter]
  rw [Finset.sum_const_nat (fun S hS => by
    rw [hcount S hS, Finset.card_powersetCard, (Finset.mem_powersetCard.mp hS).2]),
    Finset.card_powersetCard]

private lemma groupOn_card {m n : ℕ} {R : Finset (Fin n)} (h : R.card = m) :
    (groupOn R).card = m.factorial := by
  let e := (Finset.equivFinOfCardEq h).symm
  have hc := Fintype.card_congr (groupOnEquiv e)
  rw [Fintype.card_perm, Fintype.card_fin, Fintype.card_coe] at hc
  exact hc.symm

private lemma unionWeight {d n t : ℕ} (q : Fin d → ℝ) (hq : Learning.IsDistribution q)
    (mu nu : YoungDiagram) {U S T : Finset (Fin n)} {R1 R2 : Finset (Fin t)}
    (hU : U.card = t) (hP : (S,T) ∈ coverPairs mu.card nu.card U)
    (hR : R1.card = mu.card ∧ R2.card = nu.card ∧ R1 ∪ R2 = Finset.univ) :
    pairWeight q mu nu S T = pairWeight q mu nu R1 R2 := by
  obtain ⟨hs, ht, hu⟩ := mem_coverPairs.mp hP
  let e : Fin t ≃ U := (Finset.equivFinOfCardEq hU).symm
  let f := intoSupport e
  have hf : Finset.univ.map f = U := map_intoSupport_univ e
  have hS : S ⊆ Finset.univ.map f := by rw [hf, ← hu]; exact Finset.subset_union_left
  have hT : T ⊆ Finset.univ.map f := by rw [hf, ← hu]; exact Finset.subset_union_right
  obtain ⟨A, _, hA⟩ := Finset.subset_map_iff.mp hS
  obtain ⟨B, _, hB⟩ := Finset.subset_map_iff.mp hT
  rw [hA, hB, pairWeight_extend q hq]
  have hcardA : A.card = R1.card := by rw [hR.1, ← hs, hA, Finset.card_map]
  have hcardB : B.card = R2.card := by rw [hR.2.1, ← ht, hB, Finset.card_map]
  have hun : A ∪ B = Finset.univ := by
    apply Finset.map_injective f
    rw [Finset.map_union, hf, ← hA, ← hB, hu]
  obtain ⟨p, hp₁, hp₂⟩ := relabel_pair hcardA hcardB hun hR.2.2
  rw [← hp₁, ← hp₂, pairWeight_conj]

private def overlapDenominator (a b t : ℕ) : ℕ :=
  (t-a).factorial * (t-b).factorial * (a+b-t).factorial

private lemma coefficient_factorials {a b t : ℕ} (ha : a ≤ t) (hb : b ≤ t) (hab : t ≤ a + b) :
    (t.choose a * a.choose (a+b-t)) * overlapDenominator a b t = t.factorial := by
  have h₁ := Nat.choose_mul_factorial_mul_factorial ha
  have h₂ := Nat.choose_mul_factorial_mul_factorial (show a+b-t ≤ a by omega)
  rw [show a-(a+b-t) = t-b by omega] at h₂
  unfold overlapDenominator
  calc
    _ = t.choose a * (a.choose (a+b-t) * (a+b-t).factorial * (t-b).factorial) * (t-a).factorial := by
      ac_rfl
    _ = _ := by rw [h₂, h₁]

private lemma factorization_count {n a b t : ℕ} (ha : a ≤ t) (hb : b ≤ t) (hab : t ≤ a+b) :
    (n.choose t : ℝ) * ((t.choose a * a.choose (a+b-t) : ℕ) : ℝ) =
      falling n t / (overlapDenominator a b t : ℝ) := by
  have hd : (overlapDenominator a b t : ℝ) ≠ 0 := by
    unfold overlapDenominator
    positivity
  apply (eq_div_iff hd).mpr
  rw [mul_assoc, ← Nat.cast_mul, coefficient_factorials ha hb hab, falling,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_comm]

private lemma group_support_sum {d n : ℕ} (q : Fin d → ℝ) (hq : Learning.IsDistribution q)
    (mu nu : YoungDiagram) (R1 R2 : (t : ℕ) → Finset (Fin t))
    (hR : ∀ t ∈ Finset.Icc (max mu.card nu.card) (mu.card+nu.card),
      (R1 t).card = mu.card ∧ (R2 t).card = nu.card ∧ R1 t ∪ R2 t = Finset.univ) :
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard mu.card,
        ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard nu.card, pairWeight q mu nu S T) =
      ∑ t ∈ Finset.Icc (max mu.card nu.card) (mu.card+nu.card),
        ((mu.card.factorial : ℝ)*nu.card.factorial / (overlapDenominator mu.card nu.card t : ℝ)) *
          falling n t * productCharacterMean q mu nu (R1 t) (R2 t) := by
  let a := mu.card
  let b := nu.card
  let Tset := Finset.Icc (max a b) (a+b)
  let F (P : Finset (Fin n) × Finset (Fin n)) := pairWeight q mu nu P.1 P.2
  let Uset (t : ℕ) := (Finset.univ : Finset (Fin n)).powersetCard t
  have houter : ∀ P ∈ supportPairs n a b, (pairUnion P).card ∈ Tset := by
    intro P hP
    have hc := Finset.mem_product.mp hP
    exact union_range (Finset.mem_powersetCard.mp hc.1).2 (Finset.mem_powersetCard.mp hc.2).2
  have hfiber (t : ℕ) :
      ((supportPairs n a b).filter (fun P => (pairUnion P).card = t)) =
        ((supportPairs n a b).filter (fun P => pairUnion P ∈ Uset t)) := by
    ext P
    simp [Uset, Finset.mem_powersetCard]
  calc
    _ = ∑ P ∈ supportPairs n a b, F P :=
      (Finset.sum_product _ _ F).symm
    _ = ∑ t ∈ Tset, ∑ P ∈ (supportPairs n a b).filter (fun P => (pairUnion P).card = t), F P :=
      (Finset.sum_fiberwise_of_maps_to houter F).symm
    _ = ∑ t ∈ Tset, ∑ U ∈ Uset t, ∑ P ∈ coverPairs a b U, F P := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hfiber, ← Finset.sum_fiberwise_eq_sum_filter _ _ pairUnion F]
      rfl
    _ = _ := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have ⟨ha, hb⟩ := max_le_iff.mp (Finset.mem_Icc.mp ht).1
      have hab := (Finset.mem_Icc.mp ht).2
      have hRt := hR t ht
      have hU (U : Finset (Fin n)) (hU : U ∈ Uset t) :
          (∑ P ∈ coverPairs a b U, F P) =
          ((t.choose a * a.choose (a+b-t) : ℕ) : ℝ) * pairWeight q mu nu (R1 t) (R2 t) := by
        have h := (Finset.mem_powersetCard.mp hU).2
        have hw (P : Finset (Fin n) × Finset (Fin n)) (hP : P ∈ coverPairs a b U) :
            F P = pairWeight q mu nu (R1 t) (R2 t) := unionWeight q hq mu nu h hP hRt
        rw [Finset.sum_congr rfl hw, Finset.sum_const, nsmul_eq_mul,
          card_coverPairs U (h.symm ▸ ha) (h.symm ▸ hb) (h.symm ▸ hab), h]
      rw [Finset.sum_congr rfl hU, Finset.sum_const, nsmul_eq_mul]
      simp only [Uset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, ← mul_assoc]
      rw [factorization_count ha hb hab]
      unfold productCharacterMean
      change _ = _ * _ * (pairWeight q mu nu (R1 t) (R2 t) / _)
      rw [groupOn_card hRt.1, groupOn_card hRt.2.1]
      have hf₁ : (mu.card.factorial : ℝ) ≠ 0 := by positivity
      have hf₂ : (nu.card.factorial : ℝ) ≠ 0 := by positivity
      change falling n t / (overlapDenominator a b t : ℝ) * _ = _
      field_simp
      ring

end ShiftedSchurProduct

open ShiftedSchurProduct in
/-- The overlap expansion for the product of two shifted Schur observables. -/
theorem solution
    (d n : ℕ) (hd : 0 < d) (q : Fin d → ℝ) (hq : Learning.IsDistribution q)
    (mu nu : YoungDiagram)
    (R1 R2 : (t : ℕ) → Finset (Fin t))
    (hR : ∀ t ∈ Finset.Icc (max mu.card nu.card) (mu.card+nu.card),
      (R1 t).card = mu.card ∧ (R2 t).card = nu.card ∧ R1 t ∪ R2 t = Finset.univ) :
    expect (n := n) q (fun lambda => shiftedSchur mu lambda * shiftedSchur nu lambda) =
      ∑ t ∈ Finset.Icc (max mu.card nu.card) (mu.card+nu.card),
        ((mu.card.factorial : ℝ)*nu.card.factorial /
          ((t-mu.card).factorial*(t-nu.card).factorial*(mu.card+nu.card-t).factorial : ℕ)) *
        falling n t * productCharacterMean q mu nu (R1 t) (R2 t) := by
  rw [trace_shifted_action hd, trace_pairWeight, group_support_sum q hq mu nu R1 R2 hR]
  rfl
