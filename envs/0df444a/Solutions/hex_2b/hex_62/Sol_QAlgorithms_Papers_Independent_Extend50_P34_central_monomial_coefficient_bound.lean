-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P34.central_monomial_coefficient_bound
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T01:33:01.739102+00:00
-- url     : https://prove2.me/submissions/c8814228-6253-429c-8bfa-12ceabc64a1a

import Definitions.hex_0f.hex_a7.Def_QAlgorithms_Papers_Independent_Extend50_P34
import Theorems.hex_29.hex_dd.Thm_KWSpectrum_Estimator_eq_2_4_projections

set_option maxRecDepth 1000
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open scoped BigOperators Matrix
open QAlgorithms QAlgorithms.Schur
open QAlgorithms.Papers.Independent.Extend50.P34

namespace CentralMonomialBound

attribute [local instance] Classical.propDecidable

-- Young symmetrizer identities shared with the proof of the shifted Schur product expectation.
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

private lemma size_eq_sum_rows (L : YoungDiagram) : L.rowLens.sum = L.card := by
  rw [YoungDiagram.rowLens, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range, YoungDiagram.card]
  symm
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.range (L.colLen 0))]
  · apply Finset.sum_congr rfl
    intro i _
    rw [L.rowLen_eq_card]
    rfl
  · intro c hc
    exact Finset.mem_range.mpr (YoungDiagram.mem_iff_lt_colLen.mp (L.up_left_mem le_rfl (Nat.zero_le _) hc))

private lemma fullCycle_perm (m : Multiset ℕ) (n : ℕ) (hsize : m.sum = n)
    (hpos : ∀ k ∈ m, 0 < k) : ∃ p : G n, fullCycle p = m := by
  let nontriv := m.filter (fun k => 1 < k)
  let triv := m.filter (fun k => ¬ 1 < k)
  have hm : nontriv + triv = m := Multiset.filter_add_not _ _
  have ht : triv = Multiset.replicate triv.card 1 := by
    apply Multiset.eq_replicate_of_mem
    intro k hk
    obtain ⟨hkm, hk1⟩ := Multiset.mem_filter.mp hk
    have := hpos k hkm
    omega
  have hsum : nontriv.sum + triv.card = n := by
    have hts : triv.sum = triv.card := by nth_rw 1 [ht]; simp
    rw [← hts, ← Multiset.sum_add, hm, hsize]
  obtain ⟨p, hp⟩ := (Equiv.Perm.exists_with_cycleType_iff (α := Fin n) (m := nontriv)).mpr
    ⟨by rw [Fintype.card_fin]; omega, fun k hk => (Multiset.mem_filter.mp hk).2⟩
  refine ⟨p, ?_⟩
  have hsupp : p.support.card = nontriv.sum := by rw [← Equiv.Perm.sum_cycleType, hp]
  have hc : n - p.support.card = triv.card := by omega
  rw [fullCycle, hp, hc, ← ht, hm]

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

private lemma fullCycle_sum {n : ℕ} (p : G n) : (fullCycle p).sum = n := by
  have hcard : p.support.card ≤ n := by simpa using Finset.card_le_univ p.support
  simp [fullCycle, Equiv.Perm.sum_cycleType, hcard]


open Equiv.Perm Function in
private lemma via_comp {α β γ : Type} (p : Equiv.Perm α) (f : α ↪ β) (g : β ↪ γ) :
    (p.viaEmbedding f).viaEmbedding g = p.viaEmbedding (f.trans g) := by
  ext z
  by_cases hz : z ∈ Set.range g
  · obtain ⟨y, rfl⟩ := hz
    by_cases hy : y ∈ Set.range f
    · obtain ⟨x, rfl⟩ := hy
      change ((p.viaEmbedding f).viaEmbedding g) (g (f x)) =
        (p.viaEmbedding (f.trans g)) ((f.trans g) x)
      rw [viaEmbedding_apply, viaEmbedding_apply, viaEmbedding_apply]
      rfl
    · rw [viaEmbedding_apply, viaEmbedding_apply_of_notMem _ _ _ hy,
        viaEmbedding_apply_of_notMem]
      rintro ⟨x, hx⟩
      exact hy ⟨x, g.injective hx⟩
  · rw [viaEmbedding_apply_of_notMem _ _ _ hz, viaEmbedding_apply_of_notMem]
    rintro ⟨x, hx⟩
    exact hz ⟨f x, hx⟩

open Equiv.Perm in
private lemma via_equiv {α β : Type} (p : Equiv.Perm α) (e : α ≃ β) :
    p.viaEmbedding e.toEmbedding = e.permCongr p := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  change (p.viaEmbedding e.toEmbedding) (e.toEmbedding x) = (e.permCongr p) (e x)
  rw [viaEmbedding_apply]
  simp [Equiv.permCongr_apply]

private def embedSum {α : Type} [Fintype α] (d n : ℕ) (p : Equiv.Perm α) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  ∑ e : α ↪ Fin n, tensorPermutation d n (p.viaEmbedding e)

private def precomposeEmb {α β γ : Type} (e : α ≃ β) : (β ↪ γ) ≃ (α ↪ γ) where
  toFun f := e.toEmbedding.trans f
  invFun f := e.symm.toEmbedding.trans f
  left_inv f := by ext x; simp
  right_inv f := by ext x; simp

private def postcomposeEmb {α β γ : Type} (e : β ≃ γ) : (α ↪ β) ≃ (α ↪ γ) where
  toFun f := f.trans e.toEmbedding
  invFun f := f.trans e.symm.toEmbedding
  left_inv f := by ext x; simp
  right_inv f := by ext x; simp

private lemma embedSum_equiv {α β : Type} [Fintype α] [Fintype β] (d n : ℕ)
    (p : Equiv.Perm α) (e : α ≃ β) : embedSum d n (e.permCongr p) = embedSum d n p := by
  unfold embedSum
  apply Fintype.sum_equiv (precomposeEmb e)
  intro f
  rw [← via_equiv, via_comp]
  rfl

private lemma fullCycle_via {m n : ℕ} (p : G m) (e : Fin m ↪ Fin n) :
    fullCycle (p.viaEmbedding e) = fullCycle p + Multiset.replicate (n - m) 1 := by
  have ht : (p.viaEmbedding e).cycleType = p.cycleType := by
    unfold Equiv.Perm.viaEmbedding
    exact @Equiv.Perm.cycleType_extendDomain (Fin m) _ _ (Fin n) _ _
      (fun i => i ∈ Set.range e.toFun) (fun _ => Classical.propDecidable _)
      (Equiv.ofInjective e.toFun e.injective) p
  have hs : (p.viaEmbedding e).support.card = p.support.card := by
    rw [← Equiv.Perm.sum_cycleType, ht, Equiv.Perm.sum_cycleType]
  have hn := Fintype.card_le_of_injective e e.injective
  have hp := p.support.card_le_univ
  simp only [Fintype.card_fin] at hn hp
  rw [fullCycle, ht, hs, fullCycle, add_assoc, ← Multiset.replicate_add]
  congr 2
  omega

private def embedCoeffs {m n : ℕ} (p : G m) (q : G n) : ℂ :=
  ∑ e : Fin m ↪ Fin n, if p.viaEmbedding e = q then 1 else 0

private lemma embedCoeffs_class {m n : ℕ} (p : G m) (a b : G n) :
    embedCoeffs p (a * b) = embedCoeffs p (b * a) := by
  unfold embedCoeffs
  apply Fintype.sum_equiv (postcomposeEmb a.symm)
  intro e
  change (if p.viaEmbedding e = a * b then (1 : ℂ) else 0) =
    (if p.viaEmbedding (e.trans a.symm.toEmbedding) = b * a then 1 else 0)
  rw [← via_comp, via_equiv]
  have h : (a.symm.permCongr (p.viaEmbedding e) = b * a) ↔ p.viaEmbedding e = a * b := by
    change a⁻¹ * (p.viaEmbedding e) * a = b * a ↔ _
    constructor
    · intro h
      calc
        p.viaEmbedding e = a * (a⁻¹ * p.viaEmbedding e * a) * a⁻¹ := by group
        _ = a * b := by rw [h]; group
    · intro h
      rw [h]
      group
  simp only [h]

private lemma embedSum_tensorSum {d m n : ℕ} (p : G m) :
    embedSum d n p = tensorSum (embedCoeffs (n := n) p) := by
  unfold embedSum tensorSum embedCoeffs
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  congr 1
  funext e
  rw [Finset.sum_eq_single (p.viaEmbedding e)]
  · simp
  · intro q _ hq
    simp [Ne.symm hq]
  · simp

private lemma embedSum_action {d m n : ℕ} (p : G m) (Y : Partition d n) :
    embedSum d n p * isotypicProjector Y =
      (sharpParts (fullCycle p) Y.val : ℂ) • isotypicProjector Y := by
  rw [embedSum_tensorSum, tensorSum_scalar Y _ (embedCoeffs_class p),
    scalar_value Y _ (embedCoeffs_class p)]
  congr 1
  obtain ⟨L, hL, hd⟩ := Y
  subst n
  let Y : Partition d L.card := ⟨L, rfl, hd⟩
  have hsum : (∑ q, embedCoeffs p q * spechtCharacter Y q) =
      ∑ e : Fin m ↪ Fin L.card, spechtCharacter Y (p.viaEmbedding e) := by
    unfold embedCoeffs
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    simp [ite_mul]
  change (∑ q, embedCoeffs p q * spechtCharacter Y q) / (dim L : ℂ) =
    (sharpParts (fullCycle p) L : ℂ)
  rw [hsum]
  have he (e : Fin m ↪ Fin L.card) : spechtCharacter Y (p.viaEmbedding e) =
      (classCharacter L (fullCycle p + Multiset.replicate (L.card - m) 1) : ℂ) := by
    rw [← classCharacter_eq hd, fullCycle_via]
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_embedding_eq,
    Fintype.card_fin]
  rw [sharpParts, fullCycle_sum]
  split_ifs with hh
  · push_cast
    rfl
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge hh)]

private def tensorHom (d n : ℕ) : G n →* Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ where
  toFun := tensorPermutation d n
  map_one' := by ext; rfl
  map_mul' := tp_mul

private lemma sum_orderedProducts {R : Type} [Semiring R] {l : ℕ}
    (A : Fin l → Type) [∀ i, Fintype (A i)] (f : ∀ i, A i → R) :
    (List.ofFn fun i => ∑ e : A i, f i e).prod =
      ∑ e : ∀ i, A i, (List.ofFn fun i => f i (e i)).prod := by
  classical
  induction l with
  | zero => simp
  | succ l ih =>
    rw [List.ofFn_succ, List.prod_cons, ih (fun i => A i.succ) (fun i => f i.succ)]
    rw [Finset.sum_mul]
    calc
      _ = ∑ v : A 0 × (∀ i : Fin l, A i.succ),
          f 0 v.1 * (List.ofFn fun i => f i.succ (v.2 i)).prod := by
        rw [Fintype.sum_prod_type]
        simp_rw [Finset.mul_sum]
      _ = _ := by
        apply Fintype.sum_equiv (Fin.consEquiv A)
        intro e
        rw [List.ofFn_succ, List.prod_cons]
        simp

private abbrev Positions {l : ℕ} (A : Fin l → Type) := Sigma A

/-- A pattern records which input labels coincide. A row cannot repeat a label. -/
private abbrev Pattern {l : ℕ} (A : Fin l → Type) :=
  {s : Setoid (Positions A) // ∀ i, Function.Injective (fun j : A i => Quotient.mk s ⟨i, j⟩)}

private def patternRel {l : ℕ} {A : Fin l → Type} (s : Pattern A) :
    Positions A → Positions A → Bool :=
  fun x y => decide (s.val.r x y)

private lemma patternRel_inj {l : ℕ} {A : Fin l → Type} :
    Function.Injective (patternRel (A := A)) := by
  intro s t h
  apply Subtype.ext
  ext x y
  have hh := congrFun (congrFun h x) y
  simpa only [patternRel, decide_eq_decide] using hh

private instance {l : ℕ} {A : Fin l → Type} [∀ i, Finite (A i)] : Finite (Pattern A) :=
  Finite.of_injective _ patternRel_inj

private noncomputable instance {l : ℕ} {A : Fin l → Type} [∀ i, Finite (A i)] :
    Fintype (Pattern A) := Fintype.ofFinite _

private def patternRow {l : ℕ} {A : Fin l → Type} (s : Pattern A) (i : Fin l) :
    A i ↪ Quotient s.val := ⟨fun j => Quotient.mk _ ⟨i, j⟩, s.property i⟩

private def patternOf {l : ℕ} {A : Fin l → Type} {β : Type} (e : ∀ i, A i ↪ β) : Pattern A :=
  ⟨Setoid.ker (fun x : Positions A => e x.1 x.2), fun i _ _ h => (e i).injective (Quotient.exact h)⟩

/-- Classifying rowwise injections by their equality kernel. -/
private def patternEquiv {l : ℕ} {A : Fin l → Type} (β : Type) :
    (∀ i, A i ↪ β) ≃ Σ s : Pattern A, Quotient s.val ↪ β := by
  let assemble (s : Pattern A) (f : Quotient s.val ↪ β) := fun i => (patternRow s i).trans f
  have hpattern (s : Pattern A) (f : Quotient s.val ↪ β) : patternOf (assemble s f) = s := by
    apply Subtype.ext
    ext x y
    change f (Quotient.mk _ x) = f (Quotient.mk _ y) ↔ s.val.r x y
    exact ⟨fun h => Quotient.exact (f.injective h), fun h => congrArg f (Quotient.sound h)⟩
  refine (Equiv.ofBijective (fun x : Σ s : Pattern A, Quotient s.val ↪ β => assemble x.1 x.2) ?_).symm
  constructor
  · intro ⟨s,f⟩ ⟨t,g⟩ h
    change assemble s f = assemble t g at h
    have hst : s = t := by rw [← hpattern s f, ← hpattern t g, h]
    subst t
    congr 1
    ext x
    refine Quotient.inductionOn x ?_
    rintro ⟨i,j⟩
    exact congrFun (congrFun (congrArg (fun a => fun i => (a i : A i → β)) h) i) j
  · intro e
    let eval (x : Positions A) : β := e x.1 x.2
    refine ⟨⟨patternOf e, ⟨Setoid.kerLift eval, Setoid.kerLift_injective eval⟩⟩, ?_⟩
    funext i
    ext j
    rfl

private def productOn {l : ℕ} {A : Fin l → Type} {β : Type}
    (p : ∀ i, Equiv.Perm (A i)) (e : ∀ i, A i ↪ β) : Equiv.Perm β :=
  (List.ofFn fun i => (p i).viaEmbedding (e i)).prod

private lemma productOn_comp {l : ℕ} {A : Fin l → Type} {β γ : Type}
    (p : ∀ i, Equiv.Perm (A i)) (e : ∀ i, A i ↪ β) (f : β ↪ γ) :
    (productOn p e).viaEmbedding f = productOn p (fun i => (e i).trans f) := by
  change Equiv.Perm.viaEmbeddingHom f _ = _
  rw [productOn, map_list_prod, List.map_ofFn]
  simp [productOn, Function.comp_def, Equiv.Perm.viaEmbeddingHom_apply, via_comp]

private noncomputable instance {α : Type} [Finite α] (s : Setoid α) : Fintype (Quotient s) :=
  Fintype.ofFinite _

/-- After classifying equality patterns, the product is a sum of single embedding sums. -/
private lemma embedSum_product {l : ℕ} (A : Fin l → Type) [∀ i, Fintype (A i)]
    (p : ∀ i, Equiv.Perm (A i)) (d n : ℕ) :
    (List.ofFn fun i => embedSum d n (p i)).prod =
      ∑ s : Pattern A, embedSum d n (productOn p (patternRow s)) := by
  classical
  unfold embedSum
  rw [sum_orderedProducts]
  simp_rw [show ∀ e : ∀ i, A i ↪ Fin n,
      (List.ofFn fun i => tensorPermutation d n ((p i).viaEmbedding (e i))).prod =
        tensorPermutation d n (productOn p e) by
    intro e
    change _ = tensorHom d n _
    rw [productOn, map_list_prod, List.map_ofFn]
    rfl]
  refine Eq.trans ?_ (Fintype.sum_sigma (fun x : Σ s : Pattern A, Quotient s.val ↪ Fin n =>
    tensorPermutation d n ((productOn p (patternRow x.1)).viaEmbedding x.2)))
  apply Fintype.sum_equiv (patternEquiv (A := A) (Fin n))
  intro e
  rcases h : patternEquiv (A := A) (Fin n) e with ⟨s, f⟩
  have he := (patternEquiv (A := A) (Fin n)).symm_apply_apply e
  rw [h] at he
  change (fun i => (patternRow s i).trans f) = e at he
  simp only [← he, productOn_comp]

private def permFor (L : YoungDiagram) : G L.card :=
  (fullCycle_perm (L.rowLens : Multiset ℕ) L.card (size_eq_sum_rows L)
    (fun k hk => L.pos_of_mem_rowLens k hk)).choose

private lemma permFor_spec (L : YoungDiagram) : fullCycle (permFor L) = L.rowLens :=
  (fullCycle_perm (L.rowLens : Multiset ℕ) L.card (size_eq_sum_rows L)
    (fun k hk => L.pos_of_mem_rowLens k hk)).choose_spec

private lemma rowLens_inj : Function.Injective (fun L : YoungDiagram => (L.rowLens : Multiset ℕ)) := by
  intro L M h
  have hrows : L.rowLens = M.rowLens :=
    List.Perm.eq_of_sortedGE L.rowLens_sorted M.rowLens_sorted (Multiset.coe_eq_coe.mp h)
  apply YoungDiagram.ext
  ext c
  simp only [YoungDiagram.mem_cells]
  rw [← YoungDiagram.ofRowLens_to_rowLens_eq_self (μ := L),
    ← YoungDiagram.ofRowLens_to_rowLens_eq_self (μ := M)]
  simp only [YoungDiagram.mem_ofRowLens]
  simp only [hrows]

private def diagramOfCycle (m : Multiset ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLens (m.sort (· ≥ ·)) (m.pairwise_sort _).sortedGE

private lemma diagramOfCycle_spec (m : Multiset ℕ) (h : ∀ k ∈ m, 0 < k) :
    ((diagramOfCycle m).rowLens : Multiset ℕ) = m := by
  unfold diagramOfCycle
  rw [YoungDiagram.rowLens_ofRowLens_eq_self, Multiset.sort_eq]
  intro k hk
  exact h k ((Multiset.mem_sort (r := (· ≥ ·))).mp hk)

private lemma fullCycle_pos {n : ℕ} (p : G n) (k : ℕ) (hk : k ∈ fullCycle p) : 0 < k := by
  rcases Multiset.mem_add.mp hk with h | h
  · exact Nat.lt_of_lt_of_le (by decide) (Equiv.Perm.two_le_of_mem_cycleType h)
  · rw [Multiset.eq_of_mem_replicate h]
    decide

private def sharpMatrix (d n : ℕ) (L : YoungDiagram) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ := embedSum d n (permFor L)

private lemma sharpMatrix_action {d n : ℕ} (L : YoungDiagram) (Y : Partition d n) :
    sharpMatrix d n L * isotypicProjector Y = (sharp L Y.val : ℂ) • isotypicProjector Y := by
  rw [sharpMatrix, embedSum_action, permFor_spec, sharp]

private def numberedProduct {l : ℕ} (A : Fin l → Type) [∀ i, Fintype (A i)]
    (p : ∀ i, Equiv.Perm (A i)) (s : Pattern A) : G (Fintype.card (Quotient s.val)) :=
  (Fintype.equivFin (Quotient s.val)).permCongr (productOn p (patternRow s))

private def patternDiagram {l : ℕ} (A : Fin l → Type) [∀ i, Fintype (A i)]
    (p : ∀ i, Equiv.Perm (A i)) (s : Pattern A) : YoungDiagram :=
  diagramOfCycle (fullCycle (numberedProduct A p s))

private lemma embedSum_patternDiagram {l : ℕ} (A : Fin l → Type) [∀ i, Fintype (A i)]
    (p : ∀ i, Equiv.Perm (A i)) (s : Pattern A) (d n : ℕ) :
    embedSum d n (productOn p (patternRow s)) = sharpMatrix d n (patternDiagram A p s) := by
  let w := numberedProduct A p s
  let L := patternDiagram A p s
  have hL : (L.rowLens : Multiset ℕ) = fullCycle w :=
    diagramOfCycle_spec _ (fullCycle_pos w)
  have hcard : L.card = Fintype.card (Quotient s.val) := by
    rw [← size_eq_sum_rows L]
    exact (congrArg Multiset.sum hL).trans (fullCycle_sum w)
  let e := (Fintype.equivFin (Quotient s.val))
  have h1 : embedSum d n w = embedSum d n (productOn p (patternRow s)) := embedSum_equiv _ _ _ e
  rw [← h1]
  let f := finCongr hcard
  have h2 : fullCycle (f.permCongr (permFor L)) = fullCycle w := by
    rw [← via_equiv, fullCycle_via, permFor_spec, hL, Nat.sub_eq_zero_of_le hcard.ge,
      Multiset.replicate_zero, add_zero]
  have ht (g : G (Fintype.card (Quotient s.val))) :
      (fullCycle g).filter (fun k => 2 ≤ k) = g.cycleType := by
    simpa only [Equiv.Perm.parts_partition, fullCycle, Fintype.card_fin] using
      (Equiv.Perm.filter_parts_partition_eq_cycleType (σ := g))
  have hc : IsConj (f.permCongr (permFor L)) w :=
    (Equiv.Perm.isConj_iff_cycleType_eq).2 (by rw [← ht (f.permCongr (permFor L)), ← ht w, h2])
  obtain ⟨u, hu⟩ := isConj_iff.mp hc
  change u * f.permCongr (permFor L) * u⁻¹ = w at hu
  have he : u.permCongr (f.permCongr (permFor L)) = w := by
    apply Equiv.ext
    intro i
    simpa [Equiv.permCongr_apply, Equiv.Perm.mul_apply] using congrArg (fun q : G _ => q i) hu
  rw [← he, embedSum_equiv, embedSum_equiv]
  rfl

private lemma list_product_action {d n : ℕ} {l : ℕ}
    (M : Fin l → Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (c : Fin l → ℂ) (P : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (h : ∀ i, M i * P = c i • P) :
    (List.ofFn M).prod * P = (List.ofFn c).prod • P := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, mul_assoc,
      ih (fun i => M i.succ) (fun i => c i.succ) (fun i => h i.succ), Matrix.mul_smul, h,
      smul_smul, mul_comm]

private def countPatterns {l : ℕ} (A : Fin l → Type) [∀ i, Fintype (A i)]
    (p : ∀ i, Equiv.Perm (A i)) : YoungDiagram →₀ ℂ :=
  ∑ s : Pattern A, Finsupp.single (patternDiagram A p s) 1

private def observableLinear (L : YoungDiagram) : (YoungDiagram →₀ ℂ) →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ (fun M => (sharp M L : ℂ))

private lemma observableLinear_apply (L : YoungDiagram) (a : YoungDiagram →₀ ℂ) :
    observableLinear L a = complexObservable a L := by
  simp [observableLinear, complexObservable, Finsupp.linearCombination_apply, smul_eq_mul]

private lemma countPatterns_eval {l : ℕ} (k : Fin l → ℕ)
    (p : ∀ i, G (k i)) (L : YoungDiagram) :
    (List.ofFn fun i => (sharpParts (fullCycle (p i)) L : ℂ)).prod =
      complexObservable (countPatterns (fun i => Fin (k i)) p) L := by
  let Y := ownShape L
  let P := isotypicProjector Y
  let d := L.colLen 0
  let n := L.card
  have h := list_product_action (fun i => embedSum d n (p i))
    (fun i => (sharpParts (fullCycle (p i)) L : ℂ)) P (fun i => embedSum_action (p i) Y)
  have hs : (∑ s : Pattern (fun i => Fin (k i)),
        (sharp (patternDiagram (fun i => Fin (k i)) p s) L : ℂ)) =
        complexObservable (countPatterns (fun i => Fin (k i)) p) L := by
    rw [← observableLinear_apply, countPatterns, map_sum]
    simp [observableLinear]
  rw [embedSum_product (fun i => Fin (k i)) p d n, Matrix.sum_mul] at h
  simp only [embedSum_patternDiagram] at h
  change (∑ s, sharpMatrix d n (patternDiagram (fun i => Fin (k i)) p s) * isotypicProjector Y) = _ at h
  simp only [sharpMatrix_action, ← Finset.sum_smul] at h
  change (∑ s, (sharp (patternDiagram (fun i => Fin (k i)) p s) L : ℂ)) • P = _ at h
  rw [hs] at h
  exact (smul_left_injective ℂ (KWSpectrum.Estimator.eq_2_4_projections Y).1) h.symm

private lemma sharpMatrix_expansion_zero (a : YoungDiagram →₀ ℂ)
    (ha : ∀ L, complexObservable a L = 0) (d n : ℕ) (hd : 0 < d) :
    a.sum (fun L c => c • sharpMatrix d n L) = 0 := by
  let B := a.sum (fun L c => c • sharpMatrix d n L)
  have h (Y : Partition d n) : B * isotypicProjector Y = 0 := by
    simp only [B, Finsupp.sum, Matrix.sum_mul, Matrix.smul_mul, sharpMatrix_action, smul_smul,
      ← Finset.sum_smul]
    change complexObservable a Y.val • isotypicProjector Y = 0
    simp [ha]
  obtain ⟨Y⟩ := partition_nonempty hd n
  have hsum := (KWSpectrum.Estimator.eq_2_4_projections Y).2.2.2.2.1
  change B = 0
  calc
    B = B * (∑ Z : Partition d n, isotypicProjector Z) := by rw [hsum, mul_one]
    _ = 0 := by simp [Matrix.mul_sum, h]

private lemma sharpMatrix_zero_of_lt {d n : ℕ} {M : YoungDiagram} (h : n < M.card) :
    sharpMatrix d n M = 0 := by
  have hempty : IsEmpty (Fin M.card ↪ Fin n) := ⟨fun f => by
    have hh := Fintype.card_le_of_injective f f.injective
    simp only [Fintype.card_fin] at hh
    omega⟩
  simp [sharpMatrix, embedSum]

private def faithfulWord (n : ℕ) : Fin n → Fin (n + 1) := Fin.castLEEmb (Nat.le_succ n)

private lemma faithfulWord_inj (n : ℕ) : Function.Injective (faithfulWord n) :=
  (Fin.castLEEmb (Nat.le_succ n)).injective

private lemma permEntry {n : ℕ} (p q : G n) :
    tensorPermutation (n + 1) n p (faithfulWord n ∘ q.symm) (faithfulWord n) =
      if p = q then 1 else 0 := by
  classical
  have h : faithfulWord n ∘ q.symm = faithfulWord n ∘ p.symm ↔ p = q := by
    constructor
    · intro h
      have he : q.symm = p.symm := Equiv.ext fun i => faithfulWord_inj n (congrFun h i)
      exact (Equiv.symm_bijective.injective he).symm
    · intro h
      simp [h]
  simp [tensorPermutation, h]

private lemma permFor_entry_ne_zero (L : YoungDiagram) :
    sharpMatrix (L.card+1) L.card L (faithfulWord L.card ∘ (permFor L).symm)
      (faithfulWord L.card) ≠ 0 := by
  unfold sharpMatrix embedSum
  rw [Matrix.sum_apply]
  simp only [permEntry]
  let f (e : Fin L.card ↪ Fin L.card) : ℕ := if (permFor L).viaEmbedding e = permFor L then 1 else 0
  have hf : ((∑ e, f e : ℕ) : ℂ) = ∑ e : Fin L.card ↪ Fin L.card,
      if (permFor L).viaEmbedding e = permFor L then (1 : ℂ) else 0 := by simp [f]
  rw [← hf, Nat.cast_ne_zero]
  apply ne_of_gt
  apply Finset.sum_pos'
  · intro e _
    exact Nat.zero_le _
  · refine ⟨Function.Embedding.refl (Fin L.card), Finset.mem_univ _, ?_⟩
    simp [f, show (permFor L).viaEmbedding (Function.Embedding.refl (Fin L.card)) = permFor L by
      exact via_equiv (permFor L) (Equiv.refl (Fin L.card))]

private lemma otherShape_entry {L M : YoungDiagram} (hc : M.card = L.card) (hh : M ≠ L) :
    sharpMatrix (L.card+1) L.card M (faithfulWord L.card ∘ (permFor L).symm)
      (faithfulWord L.card) = 0 := by
  unfold sharpMatrix embedSum
  rw [Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro e _
  rw [permEntry, if_neg]
  intro h
  apply hh
  apply rowLens_inj
  have hp := fullCycle_via (permFor M) e
  rw [h, Nat.sub_eq_zero_of_le hc.ge, Multiset.replicate_zero, add_zero, permFor_spec, permFor_spec] at hp
  exact hp.symm

/-- At size `L.card`, evaluation at the class of `L` isolates its coefficient once the
coefficients of the smaller diagrams have been shown to vanish. -/
private lemma observable_eq_zero (a : YoungDiagram →₀ ℂ) (ha : ∀ L, complexObservable a L = 0) :
    a = 0 := by
  ext L
  change a L = 0
  induction L using WellFounded.induction (measure YoungDiagram.card).wf with
  | h L ih =>
    by_cases hz : a L = 0
    · exact hz
    have hs : L ∈ a.support := Finsupp.mem_support_iff.mpr hz
    let x := faithfulWord L.card
    let y := x ∘ (permFor L).symm
    have hm := congrArg (fun B : Matrix (Fin L.card → Fin (L.card + 1)) _ ℂ => B y x)
      (sharpMatrix_expansion_zero a ha (L.card + 1) L.card (Nat.succ_pos _))
    simp only [Finsupp.sum, Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hm
    rw [Finset.sum_eq_single_of_mem L hs] at hm
    · exact (mul_eq_zero.mp hm).resolve_right (permFor_entry_ne_zero L)
    · intro M _ hne
      rcases lt_trichotomy M.card L.card with hlt | heq | hgt
      · rw [ih M hlt, zero_mul]
      · rw [show sharpMatrix (L.card+1) L.card M y x = 0 from otherShape_entry heq hne, mul_zero]
      · simp [sharpMatrix_zero_of_lt hgt]

private lemma observable_inj (a b : YoungDiagram →₀ ℂ)
    (h : ∀ L, complexObservable a L = complexObservable b L) : a = b := by
  apply sub_eq_zero.mp
  apply observable_eq_zero
  intro L
  rw [← observableLinear_apply, map_sub, observableLinear_apply, observableLinear_apply, h, sub_self]

private lemma countPatterns_le {l : ℕ} (A : Fin l → Type) [∀ i, Fintype (A i)]
    (p : ∀ i, Equiv.Perm (A i)) (L : YoungDiagram) :
    ‖countPatterns A p L‖ ≤ Fintype.card (Pattern A) := by
  unfold countPatterns
  rw [Finsupp.finsetSum_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _s : Pattern A, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro s _
      by_cases h : patternDiagram A p s = L <;> simp [h]
    _ = _ := by simp

private lemma card_pattern_le {l : ℕ} (A : Fin l → Type) [∀ i, Fintype (A i)] :
    Fintype.card (Pattern A) ≤ 2 ^ (Fintype.card (Positions A) ^ 2) := by
  have h := Fintype.card_le_of_injective _ (patternRel_inj (A := A))
  simpa [Fintype.card_fun, pow_mul, pow_two] using h

private lemma card_pattern_le_one {l : ℕ} (A : Fin l → Type) [∀ i, Fintype (A i)]
    (h : Fintype.card (Positions A) ≤ 1) : Fintype.card (Pattern A) ≤ 1 := by
  have hsub := Fintype.card_le_one_iff_subsingleton.mp h
  apply Fintype.card_le_one_iff_subsingleton.mpr
  constructor
  intro s t
  apply Subtype.ext
  ext x y
  rw [Subsingleton.elim y x]
  exact iff_of_true (s.val.refl x) (t.val.refl x)

private lemma pow_bound (w : ℕ) (h : 2 ≤ w) :
    (2 : ℝ) ^ (w ^ 2) ≤ Real.rpow 4 ((w : ℝ)^2 * Real.log w) := by
  have hw : (2 : ℝ) ≤ w := by exact_mod_cast h
  have hl : (1 / 2 : ℝ) ≤ Real.log w := by
    refine le_trans ?_ (Real.log_le_log (by norm_num) hw)
    have h2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h2 ⊢
    exact h2
  have hr : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [← Real.sqrt_eq_rpow]
    norm_num
  rw [Real.rpow_eq_pow]
  rw [← Real.rpow_natCast, ← hr, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
  push_cast
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left hl (sq_nonneg (w : ℝ))]

private lemma log_bound {l : ℕ} (A : Fin l → Type) [∀ i, Fintype (A i)] (w : ℕ)
    (hw : 0 < w) (hcard : Fintype.card (Positions A) = w) :
    (Fintype.card (Pattern A) : ℝ) ≤ Real.rpow 4 ((w : ℝ)^2 * Real.log w) := by
  by_cases h : w = 1
  · rw [h] at hcard ⊢
    simpa [Real.rpow_eq_pow] using (show (Fintype.card (Pattern A) : ℝ) ≤ 1 by
      exact_mod_cast card_pattern_le_one A hcard.le)
  · refine le_trans ?_ (pow_bound w (by omega))
    have hb := card_pattern_le A
    rw [hcard] at hb
    exact_mod_cast hb

end CentralMonomialBound

open CentralMonomialBound in
theorem solution
    (mu : YoungDiagram) (hmu : 0 < mu.card) (a : YoungDiagram →₀ ℂ)
    (ha : ∀ lambda : YoungDiagram, (sharpMonomial mu lambda : ℂ) = complexObservable a lambda) :
    ∀ nu : YoungDiagram,
      ‖a nu‖ ≤ Real.rpow 4 ((mu.card : ℝ)^2 * Real.log mu.card) := by
  classical
  let k (i : Fin mu.rowLens.length) := mu.rowLens.get i
  have hcycle (i : Fin mu.rowLens.length) : ∃ q : G (k i), fullCycle q = {k i} := by
    apply fullCycle_perm _ _ (by simp)
    intro j hj
    rw [Multiset.mem_singleton.mp hj]
    exact mu.pos_of_mem_rowLens _ (List.get_mem _ _)
  choose p hp using hcycle
  let b := countPatterns (fun i => Fin (k i)) p
  have hab : a = b := by
    apply observable_inj
    intro L
    rw [← ha, ← countPatterns_eval k p L]
    simp only [hp, sharpMonomial, ← List.ofFn_getElem_eq_map]
    change Complex.ofRealHom _ = _
    rw [map_list_prod, List.map_ofFn]
    rfl
  have hsize : Fintype.card (Positions (fun i => Fin (k i))) = mu.card := by
    rw [Fintype.card_sigma, ← size_eq_sum_rows mu]
    simp only [Fintype.card_fin, ← List.sum_ofFn, k, List.ofFn_get]
  intro nu
  rw [hab]
  exact (countPatterns_le _ p nu).trans (log_bound _ _ hmu hsize)
