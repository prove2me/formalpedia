-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P34.absolute_centered_boundary_moment
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T03:06:27.881434+00:00
-- url     : https://prove2.me/submissions/b96f5727-f522-4044-b0b7-c155e5a4ae9c

import Definitions.hex_0f.hex_a7.Def_QAlgorithms_Papers_Independent_Extend50_P34
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Theorems.hex_29.hex_dd.Thm_KWSpectrum_Estimator_eq_2_4_projections
import Mathlib.Combinatorics.Enumerative.Composition
import Mathlib.GroupTheory.Perm.DomMulAct
import Theorems.hex_d2.hex_e8.Thm_QAlgorithms_Papers_Independent_Extend50_P34_star_power_central_expansion

set_option maxRecDepth 1000
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open scoped BigOperators Matrix
open QAlgorithms QAlgorithms.Schur
open QAlgorithms.Papers.Independent.Extend50.P34

namespace BoundaryCharacters

attribute [local instance] Classical.propDecidable

-- Young symmetrizer and central-sum identities reused from the central monomial bound.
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

private def postcomposeEmb {α β γ : Type} (e : β ≃ γ) : (α ↪ β) ≃ (α ↪ γ) where
  toFun f := f.trans e.toEmbedding
  invFun f := f.trans e.symm.toEmbedding
  left_inv f := by ext x; simp
  right_inv f := by ext x; simp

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

private def permFor (L : YoungDiagram) : G L.card :=
  (fullCycle_perm (L.rowLens : Multiset ℕ) L.card (size_eq_sum_rows L)
    (fun k hk => L.pos_of_mem_rowLens k hk)).choose

private lemma permFor_spec (L : YoungDiagram) : fullCycle (permFor L) = L.rowLens :=
  (fullCycle_perm (L.rowLens : Multiset ℕ) L.card (size_eq_sum_rows L)
    (fun k hk => L.pos_of_mem_rowLens k hk)).choose_spec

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

open Equiv Equiv.Perm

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

private abbrev FixedWords {n : ℕ} (d : ℕ) (p : G n) :=
  {x : Fin n → Fin d // x ∘ p = x}

private lemma card_fixed_words {n d : ℕ} (p : G n) :
    Fintype.card (FixedWords d p) = d^(fullCycle p).card := by
  rw [Fintype.card_congr (wordEquiv p), Fintype.card_fun, Fintype.card_fin]
  have hf : Fintype.card (Function.fixedPoints p) = n - p.support.card := by
    rw [Equiv.Perm.card_fixedPoints, Fintype.card_fin, Equiv.Perm.sum_cycleType]
  simp only [Fintype.card_sum, Fintype.card_coe, hf, fullCycle, Equiv.Perm.cycleType_def,
    Multiset.card_add, Multiset.card_map, Finset.card_def, Multiset.card_replicate]

private abbrev EqualWords {n : ℕ} (p : G n) (a b : Fin n) :=
  {x : FixedWords 2 p // x.val a = x.val b}

private lemma fixedWord_values {n d : ℕ} (p : G n) (x : FixedWords d p) (a : Fin n) :
    wordEquiv p x (cycleIndex p a) = x.val a := by
  exact congrArg (fun w : FixedWords d p => w.val a) ((wordEquiv p).symm_apply_apply x)

private def swapEqualWords {n : ℕ} (p : G n) (a b : Fin n) :
    EqualWords p a b ≃ EqualWords (p * swap a b) a b := by
  have h (x : Fin n → Fin 2) (hx : x a = x b) : x ∘ (p * swap a b) = x ↔ x ∘ p = x := by
    have hswap : x ∘ swap a b = x := by
      funext i
      by_cases hi : i = a
      · simp [hi, hx]
      · by_cases hj : i = b
        · simp [hj, hx]
        · simp [swap_apply_of_ne_of_ne hi hj]
    have hcomp : x ∘ (p * swap a b) = (x ∘ p) ∘ swap a b := rfl
    constructor
    · intro hq
      have h := congrArg (fun f : Fin n → Fin 2 => f ∘ swap a b) (hcomp.symm.trans hq)
      change ((x ∘ p) ∘ ⇑(swap a b)) ∘ ⇑(swap a b) = _ at h
      have he : (⇑(swap a b) : Fin n → Fin n) ∘ swap a b = id := by
        funext i
        exact congrArg (fun g : Equiv.Perm (Fin n) => g i) (Equiv.swap_swap a b)
      simpa only [Function.comp_assoc, he, Function.comp_id, hswap] using h
    · intro hp
      rw [hcomp, hp, hswap]
  exact
    ⟨fun x => ⟨⟨x.val.val, (h _ x.prop).mpr x.val.prop⟩, x.prop⟩,
      fun x => ⟨⟨x.val.val, (h _ x.prop).mp x.val.prop⟩, x.prop⟩, fun _ => rfl, fun _ => rfl⟩

private lemma equalWords_card_same {n : ℕ} (p : G n) (a b : Fin n) (h : p.SameCycle a b) :
    Fintype.card (EqualWords p a b) = 2^(fullCycle p).card := by
  rw [← card_fixed_words (d := 2) p]
  apply Fintype.card_congr
  apply Equiv.subtypeUnivEquiv
  intro x
  rw [← fixedWord_values p x a, ← fixedWord_values p x b, (cycleIndex_eq p a b).mpr h]

private def twoColorsEquiv {β : Type*} [DecidableEq β] (u v : β) (hne : u ≠ v) :
    (β → Fin 2) ≃ Fin 2 × {f : β → Fin 2 // f u = f v} := by
  refine
    ⟨fun f => ⟨f v, ⟨Function.update f v (f u), ?_⟩⟩,
      fun q => Function.update q.2.val v q.1, ?_, ?_⟩
  · simp [hne]
  · intro f
    funext w
    by_cases hw : w = v <;> simp [hw]
  · rintro ⟨a, ⟨f,hf⟩⟩
    apply Prod.ext (by simp)
    apply Subtype.ext
    funext w
    by_cases hw : w = v
    · simp [hw, hne, hf]
    · simp [hw]

private lemma equalWords_card_distinct {n : ℕ} (p : G n) (a b : Fin n) (h : ¬ p.SameCycle a b) :
    2 * Fintype.card (EqualWords p a b) = 2^(fullCycle p).card := by
  classical
  have hne : cycleIndex p a ≠ cycleIndex p b := fun he => h ((cycleIndex_eq p a b).mp he)
  let e : EqualWords p a b ≃ {f : (p.cycleFactorsFinset ⊕ Function.fixedPoints p) → Fin 2 //
      f (cycleIndex p a) = f (cycleIndex p b)} :=
    Equiv.subtypeEquiv (wordEquiv p) (fun x => by
      rw [fixedWord_values, fixedWord_values])
  have he := Fintype.card_congr ((wordEquiv (d := 2) p).trans
    ((twoColorsEquiv _ _ hne).trans (Equiv.prodCongr (Equiv.refl (Fin 2)) e.symm)))
  rw [card_fixed_words, Fintype.card_prod, Fintype.card_fin] at he
  exact he.symm

private lemma sign_of_fullCycle {n : ℕ} (p : G n) :
    Equiv.Perm.sign p = (-1 : ℤˣ) ^ (n + (fullCycle p).card) := by
  rw [Equiv.Perm.sign_of_cycleType, Equiv.Perm.sum_cycleType]
  have h := Finset.card_le_univ p.support
  simp only [Fintype.card_fin] at h
  have he : n + (fullCycle p).card = (p.support.card + p.cycleType.card) + 2*(n-p.support.card) := by
    simp only [fullCycle, Multiset.card_add, Multiset.card_replicate]
    omega
  rw [he, pow_add (-1 : ℤˣ) (p.support.card + p.cycleType.card), pow_mul]
  norm_num

private lemma cycle_count_swap {n : ℕ} (p : G n) (a b : Fin n) (hne : a ≠ b) :
    if p.SameCycle a b then (fullCycle (p * swap a b)).card = (fullCycle p).card + 1
    else (fullCycle (p * swap a b)).card + 1 = (fullCycle p).card := by
  classical
  let q := p * swap a b
  have heq : Fintype.card (EqualWords p a b) = Fintype.card (EqualWords q a b) :=
    Fintype.card_congr (swapEqualWords p a b)
  have hne' : (fullCycle p).card ≠ (fullCycle q).card := by
    intro h
    have he : Equiv.Perm.sign p = Equiv.Perm.sign q := by rw [sign_of_fullCycle, sign_of_fullCycle, h]
    change sign p = sign (p * swap a b) at he
    rw [map_mul, Equiv.Perm.sign_swap hne] at he
    have : (1 : ℤˣ) = -1 := by
      exact (mul_left_cancel (a := Equiv.Perm.sign p) (show _ * 1 = _ * _ by simpa only [mul_one] using he))
    norm_num at this
  have hinj := pow_right_injective₀ (by decide : (0 : ℕ) < 2) (by decide : (2 : ℕ) ≠ 1)
  by_cases hp : p.SameCycle a b <;> by_cases hq : q.SameCycle a b
  · exact (hne' (hinj (by rwa [equalWords_card_same p a b hp, equalWords_card_same q a b hq] at heq))).elim
  · rw [if_pos hp]
    change (fullCycle q).card = _
    apply hinj
    dsimp only
    rw [pow_succ', ← equalWords_card_same p a b hp, heq, equalWords_card_distinct q a b hq]
  · rw [if_neg hp]
    change (fullCycle q).card + 1 = _
    apply hinj
    dsimp only
    rw [pow_succ', ← equalWords_card_same q a b hq, ← heq, equalWords_card_distinct p a b hp]
  · exact (hne' (hinj (by dsimp only; rw [← equalWords_card_distinct p a b hp, ← equalWords_card_distinct q a b hq, heq]))).elim

end BoundaryCharacters

namespace BoundaryCharacters

open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable

private lemma fullCycle_card_le {n : ℕ} (p : G n) : (fullCycle p).card ≤ n := by
  have aux (m : Multiset ℕ) (h : ∀ x ∈ m, 0 < x) : m.card ≤ m.sum := by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a as ih =>
      have ha := h a (Multiset.mem_cons_self _ _)
      have hle := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
      simp only [Multiset.card_cons, Multiset.sum_cons]
      omega
  exact (aux (fullCycle p) (fullCycle_pos p)).trans_eq (fullCycle_sum p)

private def cycleLength {n : ℕ} (p : G n) : ℕ := n - (fullCycle p).card

private lemma cycleLength_support {n : ℕ} (p : G n) :
    cycleLength p = p.support.card - p.cycleType.card := by
  have h := p.support.card_le_univ
  simp only [Fintype.card_fin] at h
  unfold cycleLength fullCycle
  simp only [Multiset.card_add, Multiset.card_replicate]
  omega

private lemma cycleLength_le_card {n : ℕ} (p : G n) (S : Finset (Fin n))
    (hS : p.support ⊆ S) (hpos : 0 < S.card) : cycleLength p ≤ S.card - 1 := by
  rw [cycleLength_support]
  have hc := Finset.card_le_card hS
  by_cases hp : p = 1
  · simp [hp]
  · have he : p.cycleType.card ≠ 0 := fun h => hp (Equiv.Perm.cycleType_eq_zero.mp (Multiset.card_eq_zero.mp h))
    omega

private lemma cycleLength_swap {n : ℕ} (p : G n) (a b : Fin n) (hab : a ≠ b) :
    (p.SameCycle a b → cycleLength (p * swap a b) + 1 = cycleLength p) ∧
    (¬ p.SameCycle a b → cycleLength (p * swap a b) = cycleLength p + 1) := by
  have hp := fullCycle_card_le p
  have hq := fullCycle_card_le (p * swap a b)
  have h := cycle_count_swap p a b hab
  constructor
  · intro hs
    rw [if_pos hs] at h
    unfold cycleLength
    omega
  · intro hs
    rw [if_neg hs] at h
    unfold cycleLength
    omega

-- Multiplying by this swap deletes `b` from its cycle and fixes it.
private lemma prune_cycle {n : ℕ} {q : G n} {b : Fin n} (hb : b ∈ q.support) :
    ∃ a : Fin n, a ≠ b ∧ (q * swap a b) b = b ∧
       (q * swap a b).support ⊆ q.support ∧
       (q * swap a b).support.card < q.support.card ∧
       cycleLength (q * swap a b) + 1 = cycleLength q := by
  let a := q⁻¹ b
  have hab : a ≠ b := by
    intro h
    exact (mem_support.mp hb) (by rw [← h, show q a = b by simp [a], h])
  have hfix : (q * swap a b) b = b := by simp [a, mul_apply]
  have has : a ∈ q.support := by rw [mem_support]; simpa [a] using Ne.symm hab
  have hsub : (q * swap a b).support ⊆ q.support := by
    intro x hx
    by_contra hxq
    have hxa : x ≠ a := fun h => hxq (h ▸ has)
    have hxb : x ≠ b := fun h => hxq (h ▸ hb)
    apply (mem_support.mp hx)
    rw [mul_apply, swap_apply_of_ne_of_ne hxa hxb]
    exact notMem_support.mp hxq
  have hn : (q * swap a b).support ≠ q.support := fun h => (notMem_support.mpr hfix) (h ▸ hb)
  have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hn⟩)
  have hsame : q.SameCycle a b := by
    have : q a = b := by simp [a]
    rw [← this]
    exact (SameCycle.refl q a).apply_right
  exact ⟨a, hab, hfix, hsub, hlt, (cycleLength_swap q a b hab).1 hsame⟩

private lemma cycleLength_triangle_lower {n : ℕ} (p q : G n) :
    cycleLength p ≤ cycleLength (p * q) + cycleLength q := by
  induction h : q.support.card using Nat.strong_induction_on generalizing q with
  | h m ih =>
    by_cases he : q = 1
    · simp [he, cycleLength, fullCycle]
    · obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr (fun hzero => he (support_eq_empty_iff.mp hzero))
      obtain ⟨a, hab, _, _, hlt, hprune⟩ := prune_cycle hb
      have hs := ih _ (hlt.trans_eq h) (q * swap a b) rfl
      rw [← mul_assoc] at hs
      have hstep := cycleLength_swap (p * q) a b hab
      by_cases hsame : (p * q).SameCycle a b
      · have := hstep.1 hsame
        omega
      · have := hstep.2 hsame
        omega

/-- Removing points outside the intersection reduces both lengths by one at each step. -/
private lemma cycleLength_overlap {n : ℕ} (p q : G n) (A B : Finset (Fin n))
    (hp : p.support ⊆ A) (hq : q.support ⊆ B) (hpos : 0 < (A ∩ B).card) :
    cycleLength p + cycleLength q ≤ cycleLength (p * q) + 2 * ((A ∩ B).card - 1) := by
  induction h : q.support.card using Nat.strong_induction_on generalizing q with
  | h m ih =>
    by_cases hs : q.support ⊆ A
    · have hsmall := cycleLength_le_card q (A ∩ B) (Finset.subset_inter hs hq) hpos
      have := cycleLength_triangle_lower p q
      omega
    · obtain ⟨b, hb, hbA⟩ := Finset.not_subset.mp hs
      obtain ⟨a, hab, hbfix, hsub, hlt, hprune⟩ := prune_cycle hb
      have ih' := ih _ (hlt.trans_eq h) (q * swap a b) (hsub.trans hq) rfl
      let r := p * (q * swap a b)
      have hfix : r b = b := by
        change p ((q * swap a b) b) = b
        rw [hbfix]
        exact notMem_support.mp (fun hbP => hbA (hp hbP))
      have hn : ¬ r.SameCycle a b := fun he => hab (he.eq_of_right hfix)
      have he := (cycleLength_swap r a b hab).2 hn
      have hr : r * swap a b = p * q := by simp [r, mul_assoc]
      rw [hr] at he
      change cycleLength p + cycleLength (q * swap a b) ≤ cycleLength r + _ at ih'
      omega

end BoundaryCharacters

namespace BoundaryCharacters
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable

private lemma uniform_tensor (d n : ℕ) :
    piKron n (Matrix.diagonal fun _ : Fin d => (↑(1 / (d : ℝ)) : ℂ)) =
      ((d : ℂ)^n)⁻¹ • (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) := by
  classical
  ext x y
  by_cases h : x = y
  · subst y
    simp [piKron, one_div]
  · obtain ⟨i, hi⟩ : ∃ i : Fin n, x i ≠ y i := Function.ne_iff.mp h
    simp only [piKron, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, if_neg h, smul_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private abbrev TensorMatrix (d n : ℕ) := Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ

private def normalizedTrace {d n : ℕ} (M : TensorMatrix d n) : ℝ :=
  ((d : ℝ)^n)⁻¹ * M.trace.re

private lemma uniform_mass {d n : ℕ} (Y : Partition d n) :
    swSpectrum (unif d) Y = normalizedTrace (isotypicProjector Y) := by
  rw [swSpectrum, sw, effectProb]
  simp only [unif, uniform_tensor, Matrix.mul_smul, mul_one, Matrix.trace_smul, smul_eq_mul,
    ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
    normalizedTrace]

open scoped ComplexOrder in
private lemma uniform_mass_nonneg {d n : ℕ} (Y : Partition d n) :
    0 ≤ swSpectrum (unif d) Y := by
  rw [uniform_mass]
  refine mul_nonneg (by positivity) ?_
  have hy := KWSpectrum.Estimator.eq_2_4_projections Y
  have h : (isotypicProjector Y).PosSemidef := by
    simpa only [hy.2.1, hy.2.2.1] using Matrix.posSemidef_conjTranspose_mul_self (isotypicProjector Y)
  exact h.trace_nonneg.1

private lemma normalizedTrace_sum {d n : ℕ} {ι : Type*} (s : Finset ι) (M : ι → TensorMatrix d n) :
    normalizedTrace (∑ i ∈ s, M i) = ∑ i ∈ s, normalizedTrace (M i) := by
  unfold normalizedTrace
  rw [Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]

private lemma normalizedTrace_smul_real {d n : ℕ} (c : ℝ) (M : TensorMatrix d n) :
    normalizedTrace ((c : ℂ) • M) = c * normalizedTrace M := by
  simp only [normalizedTrace, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  ring

private lemma normalizedTrace_one {d n : ℕ} (hd : 0 < d) :
    normalizedTrace (1 : TensorMatrix d n) = 1 := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  simp only [normalizedTrace, Matrix.trace_one, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    ← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.ofReal_re]
  exact inv_mul_cancel₀ (pow_ne_zero _ hdR.ne')

private lemma expect_trace {d n : ℕ} (hd : 0 < d) (F : YoungDiagram → ℝ)
    (M : TensorMatrix d n) (hM : ∀ Y : Partition d n,
      M * isotypicProjector Y = ((F Y.val : ℝ) : ℂ) • isotypicProjector Y) :
    expect (n := n) (unif d) F = normalizedTrace M := by
  obtain ⟨Y⟩ := partition_nonempty hd n
  have hcomp := (KWSpectrum.Estimator.eq_2_4_projections Y).2.2.2.2.1
  conv_rhs => rw [← mul_one M, ← hcomp, Matrix.mul_sum, normalizedTrace_sum]
  unfold expect
  simp_rw [hM, normalizedTrace_smul_real, uniform_mass, mul_comm]

private lemma expect_unif_one {d n : ℕ} (hd : 0 < d) :
    expect (n := n) (unif d) (fun _ => 1) = 1 :=
  (expect_trace hd _ (1 : TensorMatrix d n) (fun Y => by simp)).trans (normalizedTrace_one hd)

private lemma trace_tensor_perm {d n : ℕ} (p : G n) :
    (tensorPermutation d n p).trace = (d : ℂ)^(fullCycle p).card := by
  classical
  rw [← Nat.cast_pow, ← card_fixed_words, Fintype.card_subtype]
  unfold Matrix.trace
  simp only [tensorPermutation, Matrix.of_apply, Matrix.diag_apply]
  have H (x : Fin n → Fin d) : x ∘ ⇑p⁻¹ = x ↔ x ∘ ⇑p = x := by
    constructor
    · intro h
      funext i
      exact (congrFun h (p i)).symm.trans (by simp)
    · intro h
      funext i
      exact (congrFun h (p⁻¹ i)).symm.trans (by simp)
  simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsets : (Finset.univ.filter (fun x : Fin n → Fin d => x = x ∘ ⇑p.symm)) =
      Finset.univ.filter (fun x : Fin n → Fin d => x ∘ ⇑p = x) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (eq_comm (a := x)).trans (H x)
  rw [hsets]

private lemma normalizedTrace_perm {d n : ℕ} (hd : 0 < d) (p : G n) :
    normalizedTrace (tensorPermutation d n p) = 1 / (d : ℝ)^cycleLength p := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have h := fullCycle_card_le p
  unfold normalizedTrace cycleLength
  rw [trace_tensor_perm, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.ofReal_re,
    show (d : ℝ)^n = (d : ℝ)^(n - (fullCycle p).card) * (d : ℝ)^(fullCycle p).card by
      rw [← pow_add, Nat.sub_add_cancel h]]
  field_simp

private lemma expect_sharp {d n : ℕ} (hd : 0 < d) (L : YoungDiagram) :
    expect (n := n) (unif d) (sharp L) = falling n L.card / (d : ℝ)^(L.card - L.colLen 0) := by
  rw [expect_trace hd _ (sharpMatrix d n L) (sharpMatrix_action L)]
  unfold sharpMatrix embedSum
  rw [normalizedTrace_sum]
  have hf (e : Fin L.card ↪ Fin n) : cycleLength ((permFor L).viaEmbedding e) =
      L.card - L.colLen 0 := by
    have hcard := Fintype.card_le_of_injective e e.injective
    simp only [Fintype.card_fin] at hcard
    have hs : ((L.rowLens : Multiset ℕ)).card = L.colLen 0 := by simp
    simp only [cycleLength, fullCycle_via, permFor_spec, Multiset.card_add, Multiset.card_replicate, hs]
    omega
  simp [normalizedTrace_perm hd, hf, Fintype.card_embedding_eq, falling, div_eq_mul_inv]

end BoundaryCharacters

namespace BoundaryCharacters
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable

private lemma cycleLength_via {m n : ℕ} (p : G m) (e : Fin m ↪ Fin n) :
    cycleLength (p.viaEmbedding e) = cycleLength p := by
  have hm := Fintype.card_le_of_injective e e.injective
  simp only [Fintype.card_fin] at hm
  unfold cycleLength
  rw [fullCycle_via, Multiset.card_add, Multiset.card_replicate]
  omega

private lemma via_support_subset {α : Type*} {n : ℕ} [Fintype α]
    (p : Equiv.Perm α) (e : α ↪ Fin n) :
    (p.viaEmbedding e).support ⊆ Finset.univ.image e := by
  intro x hx
  apply Finset.mem_image.mpr
  by_contra! hn
  apply (mem_support.mp hx)
  apply viaEmbedding_apply_of_notMem
  rintro ⟨a, rfl⟩
  exact hn a (Finset.mem_univ a) rfl

private lemma cycleLength_disjoint {n : ℕ} {p q : G n} (h : Equiv.Perm.Disjoint p q) :
    cycleLength (p * q) = cycleLength p + cycleLength q := by
  simp only [cycleLength_support, h.card_support_mul, h.cycleType_mul, Multiset.card_add]
  have hp : p.cycleType.card ≤ p.support.card := by
    have hc := fullCycle_card_le p
    have hs := Finset.card_le_univ p.support
    simp only [Fintype.card_fin] at hs
    simp only [fullCycle, Multiset.card_add, Multiset.card_replicate] at hc
    omega
  have hq : q.cycleType.card ≤ q.support.card := by
    have hc := fullCycle_card_le q
    have hs := Finset.card_le_univ q.support
    simp only [Fintype.card_fin] at hs
    simp only [fullCycle, Multiset.card_add, Multiset.card_replicate] at hc
    omega
  omega

private lemma card_pairs_at_most {a b n : ℕ} (r : ℕ) :
    Fintype.card {e : (Fin a ↪ Fin n) × (Fin b ↪ Fin n) //
      ((Finset.univ.image e.1) ∪ (Finset.univ.image e.2)).card = r} ≤
      n^r * r^(a+b) := by
  classical
  let S (e : (Fin a ↪ Fin n) × (Fin b ↪ Fin n)) := (Finset.univ.image e.1) ∪ (Finset.univ.image e.2)
  let enumerate (e : {e // (S e).card = r}) : Fin r ≃ S e.val :=
    ((finCongr e.property.symm).trans (S e.val).equivFin.symm)
  let encode (e : {e // (S e).card = r}) : (Fin r → Fin n) × ((Fin a → Fin r) × (Fin b → Fin r)) :=
    ⟨fun i => (enumerate e i).val,
      fun i => (enumerate e).symm ⟨e.val.1 i, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩,
      fun i => (enumerate e).symm ⟨e.val.2 i, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩⟩
  have he : Function.Injective encode := by
    intro e f h
    apply Subtype.ext
    apply Prod.ext <;> ext i
    · have hs (e : {e // (S e).card = r}) : (encode e).1 ((encode e).2.1 i) = e.val.1 i := by simp [encode]
      rw [← hs e, ← hs f, h]
    · have hs (e : {e // (S e).card = r}) : (encode e).1 ((encode e).2.2 i) = e.val.2 i := by simp [encode]
      rw [← hs e, ← hs f, h]
  simpa [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_add, mul_assoc] using
    Fintype.card_le_of_injective encode he

end BoundaryCharacters

namespace BoundaryCharacters
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable

private abbrev EmbPair (m n : ℕ) := (Fin m ↪ Fin n) × (Fin m ↪ Fin n)

private def rangeUnion {m n : ℕ} (e : EmbPair m n) : ℕ :=
  ((Finset.univ.image e.1) ∪ (Finset.univ.image e.2)).card

private lemma card_range_inter {m n : ℕ} (e : EmbPair m n) :
    rangeUnion e + ((Finset.univ.image e.1) ∩ (Finset.univ.image e.2)).card = 2*m := by
  simpa [rangeUnion, Finset.card_image_of_injective _ e.1.injective,
    Finset.card_image_of_injective _ e.2.injective, two_mul] using
    Finset.card_union_add_card_inter (Finset.univ.image e.1) (Finset.univ.image e.2)

private lemma permFor_length (L : YoungDiagram) : cycleLength (permFor L) = L.card - L.colLen 0 := by
  rw [cycleLength, permFor_spec]
  simp

private lemma col_le_card (L : YoungDiagram) : L.colLen 0 ≤ L.card := by
  rw [← size_eq_sum_rows L, ← YoungDiagram.length_rowLens]
  exact List.length_le_sum_of_one_le _ (fun a ha => L.pos_of_mem_rowLens a ha)

private lemma ratio_pow_le {C : ℝ} {n d r w t : ℕ} (hn : 0 < n) (hd : 0 < d)
    (hscale : (n : ℝ) ≤ C*(d : ℝ)^2) (ht : r ≥ w → 2*(r-w)+2 ≤ t) :
    ((n : ℝ)^r / (d : ℝ)^t) / (n : ℝ)^w ≤
      (max 1 C)^r * (1/(n : ℝ) + 1/(d : ℝ)^2) := by
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hnp : 0 < (n : ℝ) := by positivity
  have hdp : 0 < (d : ℝ) := by positivity
  have hC : 1 ≤ max 1 C := le_max_left _ _
  have hCr : 1 ≤ (max 1 C)^r := one_le_pow₀ hC
  by_cases hr : r < w
  · have hp : (n : ℝ)^(r+1) ≤ (n : ℝ)^w := pow_le_pow_right₀ hn1 (by omega)
    have hd1t : 1 ≤ (d : ℝ)^t := one_le_pow₀ hd1
    calc
      _ ≤ (n : ℝ)^r / (n : ℝ)^w := by
        exact div_le_div_of_nonneg_right (div_le_self (by positivity) hd1t) (by positivity)
      _ ≤ 1/(n : ℝ) := by
        apply (div_le_div_iff₀ (by positivity) hnp).2
        simpa [pow_succ] using hp
      _ ≤ _ := by nlinarith [show 0 ≤ 1/(d : ℝ)^2 by positivity,
        mul_nonneg (sub_nonneg.mpr hCr) (show 0 ≤ 1/(n : ℝ) + 1/(d : ℝ)^2 by positivity)]
  · have hr' : w ≤ r := by omega
    have hpow : (d : ℝ)^(2*(r-w)+2) ≤ (d : ℝ)^t := pow_le_pow_right₀ hd1 (ht hr')
    have hc : (n : ℝ)^(r-w) ≤ (max 1 C)^(r-w) * (d : ℝ)^(2*(r-w)) := by
      rw [pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ hnp.le (hscale.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))) _
    have hc' := pow_le_pow_right₀ hC (show r-w ≤ r by omega)
    have he : (n : ℝ)^r = (n : ℝ)^w * (n : ℝ)^(r-w) := by rw [← pow_add, Nat.add_sub_cancel' hr']
    calc
      _ = (n : ℝ)^(r-w) / (d : ℝ)^t := by rw [he]; field_simp
      _ ≤ (n : ℝ)^(r-w) / (d : ℝ)^(2*(r-w)+2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
      _ ≤ (max 1 C)^r / (d : ℝ)^2 := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        rw [pow_add]
        have hv : (n : ℝ)^(r-w) ≤ (max 1 C)^r * (d : ℝ)^(2*(r-w)) :=
          hc.trans (mul_le_mul_of_nonneg_right hc' (by positivity))
        calc
          _ ≤ ((max 1 C)^r * (d : ℝ)^(2*(r-w))) * (d : ℝ)^2 :=
            mul_le_mul_of_nonneg_right hv (by positivity)
          _ = _ := by ring
      _ ≤ _ := by
        calc
          _ = (max 1 C)^r * (1/(d : ℝ)^2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity : 0 ≤ 1/(n : ℝ))) (by positivity)

/-- Disjoint pairs of embeddings cancel from the variance. Each intersecting size
contributes at most a constant times `1/n + 1/d²` after normalization. -/
private lemma uniform_sharp_variance_bound (C : ℝ) (L : YoungDiagram) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ d n : ℕ, 0 < d → 0 < n → (n : ℝ) ≤ C*(d : ℝ)^2 →
      schurVariance (n := n) (unif d) (sharp L) / (n : ℝ)^observableWeight L ≤
        K * (1/(n : ℝ) + 1/(d : ℝ)^2) := by
  let m := L.card
  let l := L.colLen 0
  let w := observableWeight L
  let R := Finset.range (2*m+1)
  refine ⟨∑ r ∈ R, (r : ℝ)^(m+m) * (max 1 C)^r, by positivity, ?_⟩
  intro d n hd hn hscale
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  let A := sharpMatrix d n L
  have hex := expect_trace (n := n) hd _ A (sharpMatrix_action L)
  have hsq := expect_trace (n := n) hd (fun Y => (sharp L Y)^2) (A*A) (fun Y => by
    rw [mul_assoc, sharpMatrix_action, Matrix.mul_smul, sharpMatrix_action, smul_smul,
      ← Complex.ofReal_mul, pow_two])
  have hm1 := expect_unif_one (n := n) hd
  let E := expect (n := n) (unif d) (sharp L)
  have hvar : schurVariance (n := n) (unif d) (sharp L) =
      normalizedTrace (A*A) - E^2 := by
    rw [← hsq]
    unfold schurVariance
    have hterm (Y : Partition d n) : swSpectrum (unif d) Y * (sharp L Y.val - E)^2 =
        swSpectrum (unif d) Y * (sharp L Y.val)^2 - 2*E*(swSpectrum (unif d) Y * sharp L Y.val) +
          E^2 * (swSpectrum (unif d) Y * 1) := by ring
    change (∑ Y : Partition d n, swSpectrum (unif d) Y * (sharp L Y.val - E)^2) = _
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    change expect (n := n) (unif d) (fun Y => (sharp L Y)^2) - 2*E*E + E^2 *
      expect (n := n) (unif d) (fun _ => 1) = _
    rw [hm1]
    ring
  let p := permFor L
  let P (e : EmbPair m n) : G n := p.viaEmbedding e.1 * p.viaEmbedding e.2
  let z := 1 / (d : ℝ)^(m-l)
  have h2 : normalizedTrace (A*A) = ∑ e : EmbPair m n, 1/(d : ℝ)^cycleLength (P e) := by
    change normalizedTrace (embedSum d n p * embedSum d n p) = _
    unfold embedSum
    simp_rw [Matrix.sum_mul, Matrix.mul_sum, normalizedTrace_sum, ← tp_mul, normalizedTrace_perm hd]
    rw [Fintype.sum_prod_type]
  have he2 : E^2 = ∑ _ : EmbPair m n, z^2 := by
    rw [show E = normalizedTrace A from hex]
    change (normalizedTrace (embedSum d n p))^2 = _
    simp only [embedSum, normalizedTrace_sum, normalizedTrace_perm hd, cycleLength_via]
    rw [show cycleLength p = m-l from permFor_length L]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul, z]
    ring
  let term (e : EmbPair m n) : ℝ := (1/(d : ℝ)^cycleLength (P e) - z^2) / (n : ℝ)^w
  rw [hvar, h2, he2, ← Finset.sum_sub_distrib, Finset.sum_div]
  change ∑ e : EmbPair m n, term e ≤ _
  have hR (e : EmbPair m n) (_ : e ∈ (Finset.univ : Finset (EmbPair m n))) : rangeUnion e ∈ R := by
    have := card_range_inter e
    simpa [R] using (show rangeUnion e < 2*m+1 by omega)
  rw [← Finset.sum_fiberwise_of_maps_to hR term, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro r hr
  let bound := ((max 1 C)^r * (1/(n : ℝ) + 1/(d : ℝ)^2)) / (n : ℝ)^r
  have hb : 0 ≤ bound := by dsimp [bound]; positivity
  have hterm (e : EmbPair m n) (he : e ∈ Finset.univ.filter (fun e => rangeUnion e = r)) : term e ≤ bound := by
    have heR := (Finset.mem_filter.mp he).2
    let A' := Finset.univ.image e.1
    let B' := Finset.univ.image e.2
    by_cases hdis : Disjoint A' B'
    · have hD : Equiv.Perm.Disjoint (p.viaEmbedding e.1) (p.viaEmbedding e.2) := by
        rw [disjoint_iff_disjoint_support]
        exact hdis.mono (via_support_subset p e.1) (via_support_subset p e.2)
      have hlen : cycleLength (P e) = 2*(m-l) := by
        simp [P, cycleLength_disjoint hD, cycleLength_via, permFor_length, p, m, l, two_mul]
      have hz : 1 / (d : ℝ)^cycleLength (P e) = z^2 := by
        rw [hlen, Nat.mul_comm, pow_mul]
        simp only [z, div_pow, one_pow]
      simpa only [term, hz, sub_self, zero_div] using hb
    · have hpos : 0 < (A' ∩ B').card := Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hdis)
      have hlen := cycleLength_overlap (p.viaEmbedding e.1) (p.viaEmbedding e.2) A' B'
        (via_support_subset p e.1) (via_support_subset p e.2) hpos
      simp only [cycleLength_via, p, permFor_length] at hlen
      have hsize := card_range_inter e
      rw [heR] at hsize
      change r + (A' ∩ B').card = 2*m at hsize
      have hcl : l ≤ m := col_le_card L
      have hw : w = m+l := rfl
      have hlen' : r ≥ w → 2*(r-w)+2 ≤ cycleLength (P e) := by
        intro hrw
        change m-l+(m-l) ≤ cycleLength (P e) + 2*((A' ∩ B').card-1) at hlen
        omega
      have hmono := ratio_pow_le hn hd hscale hlen'
      unfold term bound
      apply (le_div_iff₀ (by positivity : 0 < (n : ℝ)^r)).2
      calc
        _ ≤ (1/(d : ℝ)^cycleLength (P e) / (n : ℝ)^w) * (n : ℝ)^r := by
          gcongr
          exact sub_le_self _ (sq_nonneg _)
        _ = _ := by ring
        _ ≤ _ := hmono
  calc
    _ ≤ ∑ _e ∈ Finset.univ.filter (fun e : EmbPair m n => rangeUnion e = r), bound := Finset.sum_le_sum hterm
    _ ≤ ((n : ℝ)^r * (r : ℝ)^(m+m)) * bound := by
      rw [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hb
      exact_mod_cast (show (Finset.univ.filter (fun e : EmbPair m n => rangeUnion e = r)).card ≤ n^r * r^(m+m) by
        rw [← Fintype.card_subtype]
        exact card_pairs_at_most r)
    _ = _ := by dsimp [bound]; field_simp

end BoundaryCharacters

namespace BoundaryComposition
attribute [local instance] Classical.propDecidable

private abbrev PartOrders (m : Multiset ℕ) : Type := {xs : List ℕ // (xs : Multiset ℕ) = m}

private lemma partOrders_length {m : Multiset ℕ} {xs : List ℕ} (h : (xs : Multiset ℕ) = m) :
    xs.length = m.card := congrArg Multiset.card h

private lemma count_ofFn_fiber (n : ℕ) (f : Fin n → ℕ) (z : ℕ) :
    Fintype.card {a // f a = z} = (List.ofFn f).count z := by
  classical
  rw [Fintype.card_subtype, List.ofFn_eq_map, List.count_eq_length_filter, List.filter_map, List.length_map]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).sublist List.filter_sublist),
      List.toFinset_filter]
  have hu : (List.finRange n).toFinset = Finset.univ := by ext; simp
  simp [hu]

private lemma exists_perm_of_perm_ofFn {n : ℕ} (f g : Fin n → ℕ)
    (h : (List.ofFn f).Perm (List.ofFn g)) : ∃ s : Equiv.Perm (Fin n), g ∘ s = f := by
  classical
  let e (z : ℕ) : {a // f a = z} ≃ {a // g a = z} := Fintype.equivOfCardEq (by
    rw [count_ofFn_fiber, count_ofFn_fiber, h.count_eq])
  exact ⟨Equiv.ofFiberEquiv e, funext (Equiv.ofFiberEquiv_map e)⟩

private noncomputable def orbitPartOrders (m : Multiset ℕ) (f : Fin m.card → ℕ)
    (hf : ((List.ofFn f) : Multiset ℕ) = m) :
    MulAction.orbit (DomMulAct (Equiv.Perm (Fin m.card))) f ≃ PartOrders m := by
  classical
  have hwmem (g : MulAction.orbit (DomMulAct (Equiv.Perm (Fin m.card))) f) :
      ((List.ofFn g.val) : Multiset ℕ) = m := by
    obtain ⟨p, hp⟩ := MulAction.mem_orbit_iff.mp g.prop
    rw [← hp]
    have hh := (DomMulAct.mk.symm p).ofFn_comp_perm f
    have hsmul : p • f = f ∘ ⇑(DomMulAct.mk.symm p) := funext fun i => by
      simp [DomMulAct.smul_apply, Equiv.Perm.smul_def]
    rw [hsmul]
    exact (Multiset.coe_eq_coe.mpr hh).trans hf
  apply Equiv.ofBijective (fun g => ⟨List.ofFn g.val, hwmem g⟩)
  constructor
  · intro a b hab
    apply Subtype.ext
    exact List.ofFn_injective (congrArg Subtype.val hab)
  · rintro ⟨ys, hys⟩
    let e : Fin m.card ≃ Fin ys.length := finCongr (partOrders_length hys).symm
    let g (i : Fin m.card) := ys.get (e i)
    have hw : List.ofFn g = ys := by
      apply List.ext_getElem
      · simpa using (partOrders_length hys).symm
      · intro i hi hi'
        simp [g, e, List.getElem_ofFn]
    have hp : (List.ofFn g).Perm (List.ofFn f) := by
      apply Multiset.coe_eq_coe.mp
      rw [hw, hys, hf]
    obtain ⟨p, h⟩ := exists_perm_of_perm_ofFn g f hp
    have hmem : g ∈ MulAction.orbit (DomMulAct (Equiv.Perm (Fin m.card))) f :=
      MulAction.mem_orbit_iff.mpr ⟨DomMulAct.mk p, by
        ext i
        simpa [DomMulAct.smul_apply, Equiv.Perm.smul_def] using congrFun h i⟩
    exact ⟨⟨g, hmem⟩, Subtype.ext hw⟩

private instance (m : Multiset ℕ) : Finite (PartOrders m) := by
  classical
  let f (i : Fin m.card) := m.toList.get ((finCongr (by simp : m.card = m.toList.length)) i)
  have hf : List.ofFn f = m.toList := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp [f, List.getElem_ofFn]
  have hfm : ((List.ofFn f) : Multiset ℕ) = m := by rw [hf, Multiset.coe_toList]
  have : Finite (DomMulAct (Equiv.Perm (Fin m.card))) := Finite.of_equiv _ DomMulAct.mk
  let _ : Finite (MulAction.orbit (DomMulAct (Equiv.Perm (Fin m.card))) f) :=
    Finite.finite_mulAction_orbit (M := DomMulAct (Equiv.Perm (Fin m.card))) f
  exact Finite.of_equiv _ (orbitPartOrders m f hfm)

private lemma card_partOrders (m : Multiset ℕ) :
    Nat.card (PartOrders m) * (∏ z ∈ m.toFinset, (m.count z).factorial) = m.card.factorial := by
  classical
  let f (i : Fin m.card) := m.toList.get ((finCongr (by simp : m.card = m.toList.length)) i)
  have hf : List.ofFn f = m.toList := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp [f, List.getElem_ofFn]
  have hfm : ((List.ofFn f) : Multiset ℕ) = m := by rw [hf, Multiset.coe_toList]
  let : Fintype (DomMulAct (Equiv.Perm (Fin m.card))) := Fintype.ofEquiv _ DomMulAct.mk
  let : Fintype (MulAction.orbit (DomMulAct (Equiv.Perm (Fin m.card))) f) := (Finite.finite_mulAction_orbit (M := DomMulAct (Equiv.Perm (Fin m.card))) f).fintype
  let : Fintype (MulAction.stabilizer (DomMulAct (Equiv.Perm (Fin m.card))) f) := Fintype.ofFinite _
  rw [← Nat.card_congr (orbitPartOrders m f hfm), Nat.card_eq_fintype_card]
  have he : (MulAction.stabilizer (DomMulAct (Equiv.Perm (Fin m.card))) f) ≃
      {g : Equiv.Perm (Fin m.card) // f ∘ g = f} :=
    Equiv.subtypeEquiv DomMulAct.mk.symm (fun _ => DomMulAct.mem_stabilizer_iff)
  have hstabs := Fintype.card_congr he
  rw [DomMulAct.stabilizer_card'] at hstabs
  have himage : Finset.univ.image f = m.toFinset := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Multiset.mem_toFinset]
    exact List.mem_ofFn.symm.trans (congrArg (z ∈ ·) hfm).to_iff
  have hcount (z : ℕ) : Fintype.card {a // f a = z} = m.count z := by
    rw [count_ofFn_fiber, hf]
    simpa only [Multiset.coe_count] using congrArg (Multiset.count z) (Multiset.coe_toList m)
  simp only [himage, hcount] at hstabs
  rw [← hstabs, MulAction.card_orbit_mul_card_stabilizer_eq_card_group]
  exact (Fintype.card_congr DomMulAct.mk.symm).trans (by rw [Fintype.card_perm, Fintype.card_fin])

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

private lemma col_le_card (L : YoungDiagram) : L.colLen 0 ≤ L.card := by
  rw [← size_eq_sum_rows L, ← YoungDiagram.length_rowLens]
  exact List.length_le_sum_of_one_le _ (fun a ha => L.pos_of_mem_rowLens a ha)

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

private lemma cycleMultiplicity_rows (mu : YoungDiagram) :
    (∏ z ∈ (mu.rowLens : Multiset ℕ).toFinset, ((mu.rowLens : Multiset ℕ).count z).factorial) = multiplicityFact mu := by
  unfold multiplicityFact
  simp only [Multiset.coe_count]
  apply Finset.prod_subset
  · intro x hx
    have hxm : x ∈ (mu.rowLens : Multiset ℕ) := Multiset.mem_toFinset.mp hx
    obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp (Multiset.singleton_le.mpr hxm)
    have he := congrArg Multiset.sum ht
    rw [Multiset.sum_coe, size_eq_sum_rows, Multiset.sum_add, Multiset.sum_singleton] at he
    exact Finset.mem_range.mpr (by omega)
  · intro x hx hnx
    have he : x ∉ (mu.rowLens : Multiset ℕ) := fun h => hnx (Multiset.mem_toFinset.mpr h)
    rw [← Multiset.coe_count, Multiset.count_eq_zero_of_notMem he, Nat.factorial_zero]


end BoundaryComposition

namespace BoundaryComposition
attribute [local instance] Classical.propDecidable

private lemma composition_length_card (a : ℕ) (ha : 0 < a) (c : Composition a) :
    (compositionAsSetEquiv a (compositionEquiv a c)).card + 1 = c.length := by
  let B := (compositionEquiv a c).boundaries
  let e : Fin (a-1) ↪ Fin (a+1) := ⟨fun i => ⟨1+(i : ℕ), by omega⟩, by
    intro i j h
    apply Fin.ext
    have hh := congrArg Fin.val h
    change 1 + (i : ℕ) = 1 + (j : ℕ) at hh
    omega⟩
  let s := compositionAsSetEquiv a (compositionEquiv a c)
  have hmap : s.map e = (B.erase 0).erase (Fin.last a) := by
    ext i
    simp only [Finset.mem_map, Finset.mem_erase]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hm : e j ∈ B := by
        change j ∈ ({j : Fin (a-1) | e j ∈ B} : Set (Fin (a-1))).toFinset at hj
        have hmem := Set.mem_toFinset.mp hj
        exact hmem
      refine ⟨?_, ?_, hm⟩
      · intro h
        have h' := congrArg Fin.val h
        change 1 + (j : ℕ) = a at h'
        have := j.isLt
        omega
      · intro h
        have h' := congrArg Fin.val h
        change 1 + (j : ℕ) = 0 at h'
        omega
    · rintro ⟨hl, h0, hm⟩
      have hp : 0 < i.val := Nat.pos_of_ne_zero (fun h => h0 (Fin.ext h))
      have hi : i.val < a := by
        have := i.isLt
        have hn : i.val ≠ a := fun h => hl (Fin.ext h)
        omega
      let j : Fin (a-1) := ⟨i.val-1, by omega⟩
      have he : e j = i := Fin.ext (show 1 + (i.val-1) = i.val by omega)
      refine ⟨j, ?_, he⟩
      change j ∈ ({j : Fin (a-1) | e j ∈ B} : Set (Fin (a-1))).toFinset
      apply Set.mem_toFinset.mpr
      change e j ∈ B
      rwa [he]
  have hz : (0 : Fin (a+1)) ∈ B := (compositionEquiv a c).zero_mem
  have hlast : Fin.last a ∈ B.erase 0 := Finset.mem_erase.mpr
    ⟨fun he => (Nat.ne_of_gt ha) (congrArg Fin.val he), (compositionEquiv a c).getLast_mem⟩
  have hc := congrArg Finset.card hmap
  simp only [Finset.card_map, Finset.card_erase_of_mem hlast, Finset.card_erase_of_mem hz] at hc
  have hB : B.card = c.length + 1 := c.card_boundaries_eq_succ_length
  have hle : 2 ≤ B.card := by
    have hh := Finset.card_pos.mpr ⟨_, hlast⟩
    rw [Finset.card_erase_of_mem hz] at hh
    omega
  change s.card + 1 = c.length
  omega

private lemma card_fixed_length_compositions (a ell : ℕ) (ha : 0 < a) (hl : 0 < ell) :
    Fintype.card {c : Composition a // c.length = ell} = (a-1).choose (ell-1) := by
  let e := (compositionEquiv a).trans (compositionAsSetEquiv a)
  have h (c : Composition a) : c.length = ell ↔ (e c).card = ell-1 := by
    have h' : (e c).card + 1 = c.length := composition_length_card a ha c
    omega
  rw [Fintype.card_congr (Equiv.subtypeEquiv (q := fun s => s.card = ell - 1) e h), Fintype.card_subtype]
  have hs : (Finset.univ.filter (fun s : Finset (Fin (a-1)) => s.card = ell-1)) =
      (Finset.univ : Finset (Fin (a-1))).powersetCard (ell-1) := by
    ext s
    simp
  rw [hs, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private abbrev Shapes (a ell : ℕ) := {L : YoungDiagram // L.card = a ∧ L.colLen 0 = ell}

private def composition_shape {a : ℕ} (c : Composition a) : YoungDiagram :=
  diagramOfCycle (c.blocks : Multiset ℕ)

private lemma composition_shape_rows {a : ℕ} (c : Composition a) :
    (composition_shape c).rowLens = (c.blocks : Multiset ℕ) :=
  diagramOfCycle_spec _ (fun x hx => c.blocks_pos (by simpa using hx))

private lemma composition_shape_card {a : ℕ} (c : Composition a) :
    (composition_shape c).card = a := by
  rw [← size_eq_sum_rows, ← Multiset.sum_coe, composition_shape_rows, Multiset.sum_coe, c.blocks_sum]

private lemma composition_shape_height {a : ℕ} (c : Composition a) :
    (composition_shape c).colLen 0 = c.length := by
  simpa using congrArg Multiset.card (composition_shape_rows c)

private def compositionShapeEquiv (a ell : ℕ) :
    {c : Composition a // c.length = ell} ≃ Σ L : Shapes a ell, PartOrders L.val.rowLens := by
  let F (c : {c : Composition a // c.length = ell}) : Σ L : Shapes a ell, PartOrders L.val.rowLens :=
    ⟨⟨composition_shape c.val, composition_shape_card c.val, (composition_shape_height c.val).trans c.prop⟩,
      ⟨c.val.blocks, (composition_shape_rows c.val).symm⟩⟩
  apply Equiv.ofBijective F
  constructor
  · intro c d h
    have hblocks := congrArg (fun v : Σ L : Shapes a ell, PartOrders L.val.rowLens => v.2.val) h
    apply Subtype.ext
    exact Composition.ext hblocks
  · rintro ⟨⟨L, hca, hhe⟩, ⟨xs, hxs⟩⟩
    let c : Composition a := ⟨xs, fun {x} hx => L.pos_of_mem_rowLens x (by
      have h : x ∈ (xs : Multiset ℕ) := hx
      rwa [hxs] at h), by simpa [size_eq_sum_rows, hca] using congrArg Multiset.sum hxs⟩
    have hl : c.length = ell := by
      simpa [c, Composition.length, hhe] using congrArg Multiset.card hxs
    have hL : composition_shape c = L := rowLens_inj ((composition_shape_rows c).trans hxs)
    refine ⟨⟨c, hl⟩, ?_⟩
    apply Sigma.ext
    · exact Subtype.ext hL
    · apply Subtype.heq_iff_coe_eq (fun x => ?_) |>.mpr
      · rfl
      · change (x : Multiset ℕ) = (composition_shape c).rowLens ↔ (x : Multiset ℕ) = L.rowLens
        rw [hL]

private def fixedShapes (a ell : ℕ) : Finset YoungDiagram :=
  (diagramsLE a).filter fun L => L.card = a ∧ L.colLen 0 = ell

private lemma mem_fixedShapes {a ell : ℕ} {L : YoungDiagram} :
    L ∈ fixedShapes a ell ↔ L.card = a ∧ L.colLen 0 = ell := by
  simp only [fixedShapes, Finset.mem_filter, diagramsLE_mem_iff]
  exact ⟨And.right, fun h => ⟨h.1.le, h⟩⟩

private lemma composition_card_sum (a ell : ℕ) (ha : 0 < a) (hl : 0 < ell) :
    (∑ L ∈ fixedShapes a ell, (1 : ℝ) / multiplicityFact L) =
      ((a-1).choose (ell-1) : ℝ) / ell.factorial := by
  let es : Shapes a ell ≃ (fixedShapes a ell : Type) :=
    Equiv.subtypeEquivRight (fun _ => mem_fixedShapes.symm)
  let : Fintype (Shapes a ell) := Fintype.ofEquiv _ es.symm
  let (L : Shapes a ell) : Fintype (PartOrders L.val.rowLens) := Fintype.ofFinite _
  have hcard := Fintype.card_congr (compositionShapeEquiv a ell)
  rw [card_fixed_length_compositions a ell ha hl, Fintype.card_sigma] at hcard
  have hL (L : Shapes a ell) : (1 : ℝ) / multiplicityFact L.val =
      (Fintype.card (PartOrders L.val.rowLens) : ℝ) / ell.factorial := by
    have he := card_partOrders (L.val.rowLens : Multiset ℕ)
    rw [Nat.card_eq_fintype_card, cycleMultiplicity_rows, Multiset.coe_card,
      YoungDiagram.length_rowLens, L.prop.2] at he
    have h' : (Fintype.card (PartOrders L.val.rowLens) : ℝ) * multiplicityFact L.val = ell.factorial := by exact_mod_cast he
    have hp : (0 : ℝ) < (multiplicityFact L.val : ℝ) := by
      unfold multiplicityFact
      exact_mod_cast Finset.prod_pos (fun j _ => Nat.factorial_pos (L.val.rowLens.count j))
    apply (div_eq_div_iff hp.ne' (by positivity)).2
    nlinarith only [h']
  rw [← Finset.sum_attach]
  change (∑ L : (fixedShapes a ell : Type), (1 : ℝ) / multiplicityFact L.val) = _
  rw [← Equiv.sum_comp es]
  change (∑ L : Shapes a ell, (1 : ℝ) / multiplicityFact L.val) = _
  simp_rw [hL]
  rw [← Finset.sum_div, ← Nat.cast_sum, ← hcard]

end BoundaryComposition

namespace BoundaryComposition
attribute [local instance] Classical.propDecidable

private def momentCoeff (k ell : ℕ) : ℝ :=
  falling k (2*ell-1) / (((k+1-ell)*ell.factorial*(ell-1).factorial : ℕ) : ℝ)

private lemma momentCoeff_eq (k ell : ℕ) (he : 1 ≤ ell) (hle : ell ≤ (k+1)/2) :
    momentCoeff k ell = falling k (ell-1) * ((k-ell).choose (ell-1) : ℝ) / ell.factorial := by
  have h₁ : ell-1 ≤ k-ell := by omega
  have h₂ : ell-1 ≤ 2*ell-1 := by omega
  have h₃ : 2*ell-1 ≤ k := by omega
  have ha := Nat.factorial_mul_descFactorial h₃
  have hb := Nat.factorial_mul_descFactorial (show ell-1 ≤ k by omega)
  have hc := Nat.choose_mul_factorial_mul_factorial h₁
  have hd : (k-(ell-1)).factorial = (k+1-ell)*(k-ell).factorial := by
    rw [show k-(ell-1) = (k-ell)+1 by omega, Nat.factorial_succ,
      show k - ell + 1 = k + 1 - ell by omega]
  rw [hd] at hb
  rw [show k-ell-(ell-1) = k-(2*ell-1) by omega] at hc
  have ha' := congrArg (fun v : ℕ => (v : ℝ)) ha
  have hb' := congrArg (fun v : ℕ => (v : ℝ)) hb
  have hc' := congrArg (fun v : ℕ => (v : ℝ)) hc
  push_cast at ha' hb' hc'
  simp only [momentCoeff, falling, Nat.cast_mul]
  have hd0 : (↑(k+1-ell) : ℝ) ≠ 0 := by exact_mod_cast (show k+1-ell ≠ 0 by omega)
  have hfac (r : ℕ) : (r.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hd0, hfac]
  apply (mul_left_cancel₀ (hfac (k-(2*ell-1))))
  calc
    _ = (k.factorial : ℝ) := by nlinarith only [ha']
    _ = _ := by
      rw [← hb', ← hc']
      ring

/-- The leading mean with a falling factorial in place of the pure power of `n`. -/
private def fallingBiane (k n d : ℕ) : ℝ :=
  ∑ ell ∈ Finset.Icc 1 ((k+1)/2),
    momentCoeff k ell * falling n (k+1-ell) / (d : ℝ)^(k+1-2*ell)

private lemma expect_leading {d n : ℕ} (k : ℕ) (hk : 1 ≤ k)
    (hs : ∀ L : YoungDiagram, expect (n := n) (unif d) (sharp L) =
      falling n L.card / (d : ℝ)^(L.card - L.colLen 0)) :
    expect (n := n) (unif d) (leading k) = fallingBiane k n d := by
  let S := (diagramsLE (k+1)).filter (fun mu => observableWeight mu = k+1)
  have hlin : expect (n := n) (unif d) (leading k) =
      ∑ L ∈ S, (falling k (L.colLen 0-1) / multiplicityFact L) *
        (falling n L.card / (d : ℝ)^(L.card - L.colLen 0)) := by
    unfold expect leading
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro L _
    rw [← hs]
    unfold expect
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro Y _
    ring
  rw [hlin]
  let T := Finset.Icc 1 ((k+1)/2)
  have hsize (L : YoungDiagram) (hL : L ∈ S) : L.card + L.colLen 0 = k+1 :=
    (Finset.mem_filter.mp hL).2
  have hT (L : YoungDiagram) (hL : L ∈ S) : L.colLen 0 ∈ T := by
    have hc := col_le_card L
    have hh := hsize L hL
    have hp : 0 < L.colLen 0 := by
      by_contra! h
      have he : L.rowLens = [] := List.length_eq_zero_iff.mp (by rw [YoungDiagram.length_rowLens]; omega)
      have hs' := size_eq_sum_rows L
      simp [he] at hs'
      omega
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hT]
  unfold fallingBiane
  apply Finset.sum_congr rfl
  intro ell he
  obtain ⟨he1, he2⟩ := Finset.mem_Icc.mp he
  have hF : S.filter (fun L => L.colLen 0 = ell) = fixedShapes (k+1-ell) ell := by
    ext L
    simp only [S, Finset.mem_filter, diagramsLE_mem_iff, observableWeight, mem_fixedShapes]
    omega
  rw [hF]
  have hsum : (∑ L ∈ fixedShapes (k+1-ell) ell,
      (falling k (L.colLen 0-1) / multiplicityFact L) *
        (falling n L.card / (d : ℝ)^(L.card - L.colLen 0))) =
      (∑ L ∈ fixedShapes (k+1-ell) ell, (1 : ℝ) / multiplicityFact L) *
        (falling k (ell-1) * (falling n (k+1-ell) / (d : ℝ)^(k+1-2*ell))) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro L hL
    obtain ⟨hc, hh⟩ := mem_fixedShapes.mp hL
    rw [hc, hh, show k+1-ell-ell = k+1-2*ell by omega]
    ring
  rw [hsum, composition_card_sum _ _ (by omega) (by omega), momentCoeff_eq k ell he1 he2,
    show k + 1 - ell - 1 = k - ell by omega]
  ring

end BoundaryComposition

namespace BoundaryComposition

private lemma falling_error (n : ℕ) (hn : 0 < n) : ∀ m : ℕ,
    (n : ℝ)^m - falling n m ≤ (m : ℝ)^2 * (n : ℝ)^(m-1) := by
  intro m
  induction m with
  | zero => simp [falling]
  | succ m ih =>
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hnm : (n : ℝ) - ((n - m : ℕ) : ℝ) ≤ (m : ℝ) := by
      by_cases h : m ≤ n
      · simp [Nat.cast_sub h]
      · rw [Nat.sub_eq_zero_of_le (by omega)]
        simpa only [Nat.cast_zero, sub_zero] using (show (n : ℝ) ≤ m by exact_mod_cast (show n ≤ m by omega))
    have hfall : falling n m ≤ (n : ℝ)^m := by
      unfold falling
      exact_mod_cast Nat.descFactorial_le_pow n m
    have hfall0 : 0 ≤ falling n m := by unfold falling; positivity
    have hnm0 : 0 ≤ (n : ℝ) - ((n - m : ℕ) : ℝ) := by
      apply sub_nonneg.mpr
      exact_mod_cast Nat.sub_le n m
    rw [show falling n (m+1) = ((n-m : ℕ) : ℝ) * falling n m by
      simp [falling, Nat.descFactorial_succ, Nat.cast_mul], pow_succ,
      Nat.succ_sub_one, Nat.cast_succ]
    have he : ((n : ℝ)^m - falling n m) * (n : ℝ) ≤ (m : ℝ)^2 * (n : ℝ)^m := by
      by_cases hm : m = 0
      · simp [hm, falling]
      · have hs : m - 1 + 1 = m := by omega
        calc
          _ ≤ ((m : ℝ)^2 * (n : ℝ)^(m-1)) * n := mul_le_mul_of_nonneg_right ih (by positivity)
          _ = _ := by rw [mul_assoc, ← pow_succ, hs]
    have hf : ((n : ℝ) - ((n - m : ℕ) : ℝ)) * falling n m ≤ (m : ℝ) * (n : ℝ)^m :=
      mul_le_mul hnm hfall hfall0 (by positivity)
    nlinarith [mul_nonneg (show 0 ≤ (m : ℝ)+1 by positivity) (show 0 ≤ (n : ℝ)^m by positivity)]

private lemma biane_normalized {k n d : ℕ} (hn : 0 < n) :
    bianeMoment k n d / Real.sqrt n = ∑ ell ∈ Finset.Icc 1 ((k+1)/2),
      momentCoeff k ell * ((n : ℝ)^(k+1-ell) / (d : ℝ)^(k+1-2*ell)) /
      (n : ℝ)^((k+1 : ℝ)/2) := by
  have hnR : 0 < (n : ℝ) := by positivity
  unfold bianeMoment
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro ell he
  have he2 := (Finset.mem_Icc.mp he).2
  have hsub : ell ≤ k+1 := by omega
  have hid : ((k+1-ell : ℕ) : ℝ) = (k+1 : ℝ)/2 + ((k : ℝ)/2+1-ell) - 1/2 := by
    push_cast [Nat.cast_sub hsub]
    ring
  rw [← Real.rpow_natCast (n : ℝ) (k+1-ell), hid, Real.rpow_sub hnR, Real.rpow_add hnR, Real.sqrt_eq_rpow]
  unfold momentCoeff
  change falling k _ / _ * (n : ℝ)^((k : ℝ)/2+1-ell) / _ / _ = _
  field_simp [Real.rpow_pos_of_pos hnR]

private lemma biane_mean_error {k : ℕ} (hk : 1 ≤ k) (C : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ d n : ℕ, 0 < d → 0 < n → (n : ℝ) ≤ C*(d : ℝ)^2 →
      |fallingBiane k n d / (n : ℝ)^((k+1 : ℝ)/2) - bianeMoment k n d / Real.sqrt n| ≤ K / n := by
  let T := Finset.Icc 1 ((k+1)/2)
  refine ⟨∑ ell ∈ T, |momentCoeff k ell| * ((k+1-ell : ℕ) : ℝ)^2 * (max 1 C)^((k+1-2*ell : ℕ) : ℝ),
    Finset.sum_nonneg (fun _ _ => by positivity), ?_⟩
  intro d n hd hn hscale
  have hnR : 0 < (n : ℝ) := by positivity
  have hdR : 0 < (d : ℝ) := by positivity
  have hCs : (n : ℝ) ≤ max 1 C * (d : ℝ)^2 := hscale.trans
    (mul_le_mul_of_nonneg_right (le_max_right 1 C) (by positivity))
  rw [biane_normalized hn, fallingBiane, Finset.sum_div, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ T).trans (Finset.sum_le_sum ?_)
  intro ell he
  obtain ⟨he1, he2⟩ := Finset.mem_Icc.mp he
  let m := k+1-ell
  let t := k+1-2*ell
  let z := (n : ℝ)^((k+1 : ℝ)/2)
  have hm : 0 < m := by dsimp [m]; omega
  have hcast : (m : ℝ) = (k+1 : ℝ)/2 + (t : ℝ)/2 := by
    have h₁ : ell ≤ k+1 := by omega
    have h₂ : 2*ell ≤ k+1 := by omega
    dsimp [m, t]
    push_cast [Nat.cast_sub h₁, Nat.cast_sub h₂]
    ring
  have hpow : (n : ℝ)^m = z * (n : ℝ)^((t : ℝ)/2) := by
    rw [← Real.rpow_natCast, hcast, Real.rpow_add hnR]
  have ht : (n : ℝ)^((t : ℝ)/2) ≤ (max 1 C)^((t : ℝ)/2) * (d : ℝ)^t := by
    have h := Real.rpow_le_rpow hnR.le hCs (show 0 ≤ (t : ℝ)/2 by positivity)
    rw [Real.mul_rpow (by positivity : 0 ≤ max 1 C) (by positivity : 0 ≤ (d : ℝ)^2), ← Real.rpow_natCast (d : ℝ) 2,
      ← Real.rpow_mul hdR.le, Nat.cast_ofNat, show (2 : ℝ)*((t : ℝ)/2) = t by ring, Real.rpow_natCast] at h
    exact h
  have hCpow' : (max 1 C)^((t : ℝ)/2) ≤ (max 1 C)^(t : ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le (le_max_left _ _)
    linarith [show (0 : ℝ) ≤ t by positivity]
  have heq : momentCoeff k ell * falling n m / (d : ℝ)^t / z -
      momentCoeff k ell * ((n : ℝ)^m / (d : ℝ)^t) / z =
      momentCoeff k ell * (falling n m - (n : ℝ)^m) / ((d : ℝ)^t * z) := by ring
  change |momentCoeff k ell * falling n m / (d : ℝ)^t / z -
      momentCoeff k ell * ((n : ℝ)^m / (d : ℝ)^t) / z| ≤
      |momentCoeff k ell| * (m : ℝ)^2 * (max 1 C)^(t : ℝ) / n
  have hf0 : falling n m ≤ (n : ℝ)^m := by
    unfold falling
    exact_mod_cast Nat.descFactorial_le_pow n m
  have hx : falling n m - (n : ℝ)^m ≤ 0 := sub_nonpos.mpr hf0
  have hden : 0 < (d : ℝ)^t * z := by dsimp [z]; positivity
  rw [heq, abs_div, abs_mul, abs_of_nonpos hx, abs_of_pos hden, neg_sub]
  calc
    _ ≤ |momentCoeff k ell| * ((m : ℝ)^2 * (n : ℝ)^(m-1)) / ((d : ℝ)^t * z) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (falling_error n hn m) (abs_nonneg _)) hden.le
    _ = (|momentCoeff k ell| * (m : ℝ)^2) *
        ((n : ℝ)^((t : ℝ)/2) / (d : ℝ)^t) / n := by
      have he' : (n : ℝ)^(m-1) * n = (n : ℝ)^m := by rw [← pow_succ, show m-1+1 = m by omega]
      apply (eq_div_iff hnR.ne').2
      rw [div_mul_eq_mul_div, mul_assoc (|momentCoeff k ell|) _ (n : ℝ),
        mul_assoc ((m : ℝ)^2), he', hpow]
      have hz : 0 < z := Real.rpow_pos_of_pos hnR _
      field_simp [hz.ne']
    _ ≤ _ := by
      have hb : (n : ℝ)^((t : ℝ)/2) / (d : ℝ)^t ≤ (max 1 C)^(t : ℝ) :=
        (div_le_iff₀ (by positivity)).2 (ht.trans (mul_le_mul_of_nonneg_right hCpow' (by positivity)))
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity)) hnR.le

end BoundaryComposition

open MeasureTheory Set

namespace BoundaryMoment

private def tentMoment (m : ℕ) (z x : ℝ) : ℝ := x ^ m * max 0 (1 - |x - z|)

private lemma tentMoment_support (m : ℕ) (z : ℝ) :
    Function.support (tentMoment m z) ⊆ Ioo (z - 1) (z + 1) := by
  intro x hx
  by_contra h
  simp only [mem_Ioo, not_and_or, not_lt] at h
  have habs : 1 ≤ |x - z| := by
    rcases h with h | h
    · have : -(x - z) ≤ |x - z| := neg_le_abs _
      linarith
    · have : x - z ≤ |x - z| := le_abs_self _
      linarith
  exact hx (by simp [tentMoment, max_eq_left (sub_nonpos.mpr habs)])

private lemma tentMoment_continuous (m : ℕ) (z : ℝ) : Continuous (tentMoment m z) := by
  unfold tentMoment
  fun_prop

private lemma tentMoment_integrable (m : ℕ) (z : ℝ) : Integrable (tentMoment m z) :=
  (tentMoment_continuous m z).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      ((tentMoment_support m z).trans Ioo_subset_Icc_self))

private lemma affine_integral (m : ℕ) (a b u v : ℝ) :
    ((m + 2 : ℝ) * (m + 1 : ℝ)) * (∫ x in u..v, x ^ m * (a + b * x)) =
      (((m + 2 : ℝ) * a * v ^ (m + 1)) + ((m + 1 : ℝ) * b * v ^ (m + 2))) -
      (((m + 2 : ℝ) * a * u ^ (m + 1)) + ((m + 1 : ℝ) * b * u ^ (m + 2))) := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x _
    have d₁ := (hasDerivAt_pow (m + 1) x).const_mul ((m + 2 : ℝ) * a)
    have d₂ := (hasDerivAt_pow (m + 2) x).const_mul ((m + 1 : ℝ) * b)
    convert d₁.add d₂ using 1
    · rfl
    push_cast
    rw [pow_succ x m]
    ring
  · exact (by fun_prop : Continuous fun x : ℝ => ((m + 2 : ℝ) * (m + 1 : ℝ)) *
      (x ^ m * (a + b * x))).intervalIntegrable u v

private lemma tent_integral (m : ℕ) (z : ℝ) :
    ((m + 2 : ℝ) * (m + 1 : ℝ)) * (∫ x, tentMoment m z x) =
      (z + 1) ^ (m + 2) - 2 * z ^ (m + 2) + (z - 1) ^ (m + 2) := by
  have hwhole := intervalIntegral.integral_eq_integral_of_support_subset
    ((tentMoment_support m z).trans Ioo_subset_Ioc_self) (μ := volume)
  rw [← hwhole, ← intervalIntegral.integral_add_adjacent_intervals
    ((tentMoment_continuous m z).intervalIntegrable (z - 1) z)
    ((tentMoment_continuous m z).intervalIntegrable z (z + 1))]
  have hl : (∫ x in z-1..z, tentMoment m z x) = ∫ x in z-1..z, x ^ m * ((1-z) + 1*x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith : z - 1 ≤ z)] at hx
    have hleft : z - 1 ≤ x := hx.1
    have hright : x ≤ z := hx.2
    rw [tentMoment, abs_of_nonpos (by linarith : x-z ≤ 0), max_eq_right (by linarith)]
    ring
  have hr : (∫ x in z..z+1, tentMoment m z x) = ∫ x in z..z+1, x ^ m * ((1+z) + (-1)*x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith : z ≤ z + 1)] at hx
    have hleft : z ≤ x := hx.1
    have hright : x ≤ z + 1 := hx.2
    rw [tentMoment, abs_of_nonneg (by linarith : 0 ≤ x-z), max_eq_right (by linarith)]
    ring
  rw [hl, hr, mul_add, affine_integral, affine_integral]
  simp only [show ∀ x : ℝ, x ^ (m + 2) = x ^ (m + 1) * x from fun x => pow_succ x (m+1)]
  ring

private lemma tildePower_cells (m : ℕ) (L : YoungDiagram) :
    tildePower (m + 2) L = ∑ c ∈ L.cells,
      (((content c : ℝ) + 1) ^ (m + 2) - 2 * (content c : ℝ) ^ (m + 2) +
        ((content c : ℝ) - 1) ^ (m + 2)) := by
  have hi : (∫ x : ℝ, x ^ m * ((russian L x - |x|) / 2)) =
      ∫ x : ℝ, ∑ c ∈ L.cells, tentMoment m (content c) x := by
    congr 1
    funext x
    simp only [russian, add_sub_cancel_left, ← Finset.mul_sum, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    rw [Finset.mul_sum]
    rfl
  unfold tildePower
  simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega, Nat.cast_add,
    Nat.cast_ofNat, Nat.cast_one, hi]
  rw [integral_finsetSum L.cells (fun c _ => tentMoment_integrable m (content c)), Finset.mul_sum]
  exact Finset.sum_congr rfl (fun c _ => tent_integral m (content c))

private lemma sum_cells_by_row (L : YoungDiagram) (g : ℕ × ℕ → ℝ) :
    (∑ c ∈ L.cells, g c) = ∑ i ∈ Finset.range (L.colLen 0),
      ∑ j ∈ Finset.range (L.rowLen i), g (i, j) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst)
    (t := Finset.range (L.colLen 0)) (fun c hc => Finset.mem_range.mpr
      (YoungDiagram.mem_iff_lt_colLen.mp (L.up_left_mem le_rfl (Nat.zero_le _) hc))) g]
  apply Finset.sum_congr rfl
  intro i _
  let e : ℕ ↪ ℕ × ℕ := ⟨Prod.mk i, fun _ _ h => congrArg Prod.snd h⟩
  change _ = ∑ j ∈ Finset.range (L.rowLen i), g (e j)
  rw [← Finset.sum_map _ e g]
  congr 1
  ext c
  rcases c with ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_range]
  change ((a, b) ∈ L.cells ∧ a = i) ↔ (∃ j, j < L.rowLen i ∧ (i, j) = (a, b))
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨b, h, rfl⟩
  · rintro ⟨j, h, hj⟩
    cases hj
    exact ⟨h, rfl⟩

/-- The boundary integral is a difference of the two row-endpoint powers at adjacent shifts. -/
private lemma tildePower_starShift (s : ℕ) (hs : 2 ≤ s) (L : YoungDiagram) :
    tildePower s L = starShift s (-1) L - starShift s 0 L := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, s = m + 2 := ⟨s - 2, by omega⟩
  rw [tildePower_cells, sum_cells_by_row]
  unfold starShift
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let g (j : ℕ) : ℝ := ((j : ℝ) - (i : ℝ)) ^ (m + 2) - ((j : ℝ) - (i : ℝ) - 1) ^ (m + 2)
  trans ∑ j ∈ Finset.range (L.rowLen i), (g (j + 1) - g j)
  · apply Finset.sum_congr rfl
    intro j _
    push_cast [g, content]
    ring
  · rw [Finset.sum_range_sub]
    simp only [g, Nat.cast_zero]
    ring

end BoundaryMoment

namespace BoundaryMoment

private def boundaryCoeff (k j : ℕ) : ℚ :=
    ((k + 1).choose j : ℚ) * ((1/2 : ℚ)^(k+1-j) - (-1/2 : ℚ)^(k+1-j))

private lemma starShift_binomial (s : ℕ) (u : ℝ) (L : YoungDiagram) :
    starShift s (-1/2-u) L = ∑ j ∈ Finset.range (s+1),
      (s.choose j : ℝ) * u ^ (s-j) * starPower j L := by
  unfold starPower starShift
  have hp (x : ℝ) : (x + u)^s = ∑ j ∈ Finset.range (s+1),
      (s.choose j : ℝ) * u ^ (s-j) * x^j := by
    rw [add_pow]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [show ∀ x : ℝ, x - (-1/2 - u) = (x - (-1/2)) + u by intro x; ring,
    hp, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Exact lower-degree correction converting the integral to shifted powers. -/
private lemma tildePower_starPower (k : ℕ) (hk : 1 ≤ k) (L : YoungDiagram) :
    tildePower (k+1) L = (k+1 : ℝ) * starPower k L +
      ∑ j ∈ Finset.range k, (boundaryCoeff k j : ℝ) * starPower j L := by
  rw [tildePower_starShift _ (by omega),
    show (-1 : ℝ) = -1/2-1/2 by norm_num, show (0 : ℝ) = -1/2-(-1/2) by norm_num,
    starShift_binomial, starShift_binomial, ← Finset.sum_sub_distrib]
  have he : (∑ j ∈ Finset.range (k + 1 + 1),
        ((↑((k + 1).choose j) : ℝ) * (1/2)^(k+1-j) * starPower j L -
          ↑((k + 1).choose j) * (-1/2)^(k+1-j) * starPower j L)) =
      ∑ j ∈ Finset.range (k+1+1), (boundaryCoeff k j : ℝ) * starPower j L := by
    apply Finset.sum_congr rfl
    intro j _
    simp only [boundaryCoeff, Rat.cast_mul, Rat.cast_natCast, Rat.cast_sub, Rat.cast_pow,
      Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat]
    ring
  rw [he, Finset.sum_range_succ, Finset.sum_range_succ]
  have htop : (boundaryCoeff k k : ℝ) = (k+1 : ℝ) := by
    simp [boundaryCoeff, show k + 1 - k = 1 by omega]
    ring
  have hzero : boundaryCoeff k (k+1) = 0 := by simp [boundaryCoeff]
  rw [htop, hzero]
  simp [add_comm]

end BoundaryMoment

namespace BoundaryMoment
attribute [local instance] Classical.propDecidable

private def leadingTerms (k : ℕ) : Finset YoungDiagram :=
  (diagramsLE (k+1)).filter (fun mu => observableWeight mu = k+1)

private def leadingCoeff (k : ℕ) (L : YoungDiagram) : ℝ :=
  falling k (L.colLen 0-1) / multiplicityFact L

private lemma observable_eval_smul (a : YoungDiagram →₀ ℚ) (c : ℚ) (L : YoungDiagram) :
    observable (c • a) L = (c : ℝ) * observable a L := by
  let eval : (YoungDiagram →₀ ℚ) →ₗ[ℚ] ℝ := Finsupp.linearCombination ℚ (fun mu => sharp mu L)
  change eval (c • a) = _
  rw [map_smul]
  rfl

private lemma observable_eval_add (a b : YoungDiagram →₀ ℚ) (L : YoungDiagram) :
    observable (a+b) L = observable a L + observable b L := by
  let eval : (YoungDiagram →₀ ℚ) →ₗ[ℚ] ℝ := Finsupp.linearCombination ℚ (fun mu => sharp mu L)
  exact map_add eval a b

private def leadExpansion (j : ℕ) : YoungDiagram →₀ ℚ :=
  ∑ L ∈ leadingTerms j, Finsupp.single L ((j.descFactorial (L.colLen 0-1) : ℚ) / multiplicityFact L)

private lemma observable_leadExpansion (j : ℕ) (L : YoungDiagram) :
    observable (leadExpansion j) L = leading j L := by
  let eval : (YoungDiagram →₀ ℚ) →ₗ[ℚ] ℝ := Finsupp.linearCombination ℚ (fun mu => sharp mu L)
  change eval (leadExpansion j) = _
  unfold leadExpansion
  rw [map_sum]
  simp [eval, leadingTerms, leading, Finsupp.linearCombination_single, falling, Rat.smul_def]

private lemma starPower_expansion (j : ℕ) :
    ∃ a : YoungDiagram →₀ ℚ, (∀ L ∈ a.support, observableWeight L ≤ j+1) ∧
      ∀ L, starPower j L = observable a L := by
  by_cases hj : j = 0
  · subst j
    exact ⟨0, by simp, fun L => by simp [starPower, starShift, observable]⟩
  · obtain ⟨r, hr, he⟩ := star_power_central_expansion j (Nat.pos_of_ne_zero hj)
    refine ⟨leadExpansion j + r, ?_, fun L => ?_⟩
    · intro L hL
      rcases Finset.mem_union.mp (Finsupp.support_add hL) with h | h
      · have hsup := Finsupp.support_finsetSum (s := leadingTerms j)
          (f := fun L => Finsupp.single L ((j.descFactorial (L.colLen 0-1) : ℚ) / multiplicityFact L)) h
        obtain ⟨mu, hm, hL⟩ := Finset.mem_biUnion.mp hsup
        have : L = mu := (Finsupp.support_single_subset hL |> Finset.mem_singleton.mp)
        subst L
        exact ((Finset.mem_filter.mp hm).2 : observableWeight mu = j+1).le
      · exact (hr L h).trans (Nat.le_succ _)
    · rw [observable_eval_add, observable_leadExpansion, (he L).1]

private lemma boundary_expansion (k : ℕ) (hk : 1 ≤ k) :
    ∃ a : YoungDiagram →₀ ℚ, (∀ L ∈ a.support, observableWeight L ≤ k) ∧
      ∀ L : YoungDiagram, tildePower (k+1) L / (k+1 : ℝ) = leading k L + observable a L := by
  obtain ⟨r, hr, he⟩ := star_power_central_expansion k hk
  choose a ha hs using starPower_expansion
  let b (j : ℕ) : YoungDiagram →₀ ℚ := (boundaryCoeff k j / (k+1 : ℚ)) • a j
  refine ⟨r + ∑ j ∈ Finset.range k, b j, ?_, ?_⟩
  · intro L hL
    rcases Finset.mem_union.mp (Finsupp.support_add hL) with h | h
    · exact hr L h
    · obtain ⟨j, hj, hb⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum h)
      have hsa : L ∈ (a j).support := by
        by_contra hnot
        have : a j L = 0 := Finsupp.notMem_support_iff.mp hnot
        exact (Finsupp.mem_support_iff.mp hb) (by simp [b, this])
      exact (ha j L hsa).trans (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
  · intro L
    rw [tildePower_starPower k hk L, (he L).1, observable_eval_add]
    have hsum : observable (∑ j ∈ Finset.range k, b j) L =
        (∑ j ∈ Finset.range k, (boundaryCoeff k j : ℝ) * starPower j L) / (k+1 : ℝ) := by
      let eval : (YoungDiagram →₀ ℚ) →ₗ[ℚ] ℝ := Finsupp.linearCombination ℚ (fun mu => sharp mu L)
      change eval _ = _
      rw [map_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      change observable (b j) L = _
      dsimp only [b]
      rw [observable_eval_smul, ← hs j L]
      push_cast
      ring
    rw [hsum]
    field_simp
    ring

end BoundaryMoment


namespace BoundaryConvergence

open BoundaryCharacters BoundaryComposition BoundaryMoment

private def UniformZero (C : ℝ) (f : ℕ → ℕ) (F : ℕ → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d₀ : ℕ, 2 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
    ∀ n : ℕ, 0 < n → f d ≤ n → (n : ℝ) ≤ C*d^2 → F d n ≤ ε

private lemma uniformZero_of_bound (C : ℝ) (f : ℕ → ℕ) (hf : Diverges f)
    {F : ℕ → ℕ → ℝ} (K : ℝ) (_hK : 0 ≤ K)
    (hF : ∀ d n : ℕ, 0 < d → 0 < n → (n : ℝ) ≤ C*(d : ℝ)^2 →
      F d n ≤ K * (1 / (n : ℝ) + 1 / (d : ℝ)^2)) : UniformZero C f F := by
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt ((2*K+1)/ε)
  obtain ⟨D, hD⟩ := hf M
  refine ⟨max (max 2 M) D, by omega, ?_⟩
  intro d hd n hn hfn hscale
  have hd₀ : 0 < d := by omega
  have hMn : M ≤ n := (hD d (by omega)).trans hfn
  have hMd : M ≤ d := by omega
  have hnR : 0 < (n : ℝ) := by positivity
  have hdR : 0 < (d : ℝ) := by positivity
  have hdn : 1 ≤ (d : ℝ) := by exact_mod_cast hd₀
  have hMε : 2*K+1 < (M : ℝ)*ε := (div_lt_iff₀ hε).mp hM
  have hKn : K * (1 / (n : ℝ)) ≤ ε/2 := by
    rw [mul_one_div]
    apply (div_le_iff₀ hnR).2
    have hn' : (M : ℝ)*ε ≤ n*ε := mul_le_mul_of_nonneg_right (by exact_mod_cast hMn) hε.le
    nlinarith only [hMε, hn']
  have hKd : K * (1 / (d : ℝ)^2) ≤ ε/2 := by
    rw [mul_one_div]
    apply (div_le_iff₀ (sq_pos_of_pos hdR)).2
    have ht : (M : ℝ) ≤ (d : ℝ)^2 := (show (M : ℝ) ≤ d by exact_mod_cast hMd).trans (by nlinarith)
    have hd' := mul_le_mul_of_nonneg_right ht hε.le
    nlinarith only [hMε, hd']
  exact (hF d n hd₀ hn hscale).trans (by rw [mul_add]; linarith only [hKn, hKd])

private lemma UniformZero.mono {C : ℝ} {f : ℕ → ℕ} {F G : ℕ → ℕ → ℝ}
    (hG : UniformZero C f G) (hFG : ∀ d n : ℕ, 0 < d → 0 < n →
      (n : ℝ) ≤ C*(d : ℝ)^2 → F d n ≤ G d n) : UniformZero C f F := by
  intro ε hε
  obtain ⟨D, hD, h⟩ := hG ε hε
  exact ⟨D, hD, fun d hd n hn hf hs => (hFG d n (by omega) hn hs).trans (h d hd n hn hf hs)⟩

private lemma UniformZero.add {C : ℝ} {f : ℕ → ℕ} {F G : ℕ → ℕ → ℝ}
    (hF : UniformZero C f F) (hG : UniformZero C f G) :
    UniformZero C f (fun d n => F d n + G d n) := by
  intro ε hε
  obtain ⟨D, hD, h⟩ := hF (ε/2) (by positivity)
  obtain ⟨D', hD', h'⟩ := hG (ε/2) (by positivity)
  refine ⟨max D D', by omega, fun d hd n hn hf hs => ?_⟩
  have h₁ := h d (by omega) n hn hf hs
  have h₂ := h' d (by omega) n hn hf hs
  linarith only [h₁, h₂]

private lemma UniformZero.scale {C : ℝ} {f : ℕ → ℕ} {F : ℕ → ℕ → ℝ}
    (hF : UniformZero C f F) (a : ℝ) (ha : 0 ≤ a) :
    UniformZero C f (fun d n => a * F d n) := by
  intro ε hε
  obtain ⟨D, hD, h⟩ := hF (ε/(a+1)) (by positivity)
  refine ⟨D, hD, fun d hd n hn hf hs => ?_⟩
  have h₁ := mul_le_mul_of_nonneg_left (h d hd n hn hf hs) ha
  have h₂ : a * (ε/(a+1)) ≤ ε := by
    rw [mul_div_assoc']
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith only [hε])
  exact h₁.trans h₂

private lemma UniformZero.sqrt {C : ℝ} {f : ℕ → ℕ} {F : ℕ → ℕ → ℝ}
    (hF : UniformZero C f F) : UniformZero C f (fun d n => Real.sqrt (F d n)) := by
  intro ε hε
  obtain ⟨D, hD, h⟩ := hF (ε^2) (sq_pos_of_pos hε)
  refine ⟨D, hD, fun d hd n hn hf hs => ?_⟩
  simpa only [Real.sqrt_sq hε.le] using Real.sqrt_le_sqrt (h d hd n hn hf hs)

private lemma UniformZero.sum {C : ℝ} {f : ℕ → ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → ℕ → ℕ → ℝ) (hF : ∀ i ∈ s, UniformZero C f (F i)) :
    UniformZero C f (fun d n => ∑ i ∈ s, F i d n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ε hε
    exact ⟨2, le_rfl, fun _ _ _ _ _ _ => by simpa using hε.le⟩
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (hF i (Finset.mem_insert_self ..)).add
      (ih (fun j hj => hF j (Finset.mem_insert_of_mem hj)))

private lemma expect_mono_unif {d n : ℕ} {F G : YoungDiagram → ℝ} (h : ∀ L, F L ≤ G L) :
    expect (n := n) (unif d) F ≤ expect (n := n) (unif d) G := by
  exact Finset.sum_le_sum (fun Y _ => mul_le_mul_of_nonneg_left (h Y.val) (uniform_mass_nonneg Y))

private lemma expect_sum_unif {d n : ℕ} {ι : Type*} (s : Finset ι) (F : ι → YoungDiagram → ℝ) :
    expect (n := n) (unif d) (fun L => ∑ i ∈ s, F i L) = ∑ i ∈ s, expect (n := n) (unif d) (F i) := by
  simp only [expect, Finset.mul_sum]
  rw [Finset.sum_comm]

private lemma expect_mul_unif {d n : ℕ} (c : ℝ) (F : YoungDiagram → ℝ) :
    expect (n := n) (unif d) (fun L => c * F L) = c * expect (n := n) (unif d) F := by
  unfold expect
  simp_rw [mul_left_comm (swSpectrum _ _) c, ← Finset.mul_sum]

private lemma expect_abs_le_sqrt {d n : ℕ} (hd : 0 < d) (F : YoungDiagram → ℝ) :
    expect (n := n) (unif d) (fun L => |F L|) ≤ Real.sqrt (expect (n := n) (unif d) (fun L => (F L)^2)) := by
  let w (Y : Partition d n) := swSpectrum (unif d) Y
  have hw (Y : Partition d n) : 0 ≤ w Y := uniform_mass_nonneg Y
  have hs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Partition d n))
    (fun Y => Real.sqrt (w Y)) (fun Y => Real.sqrt (w Y)*|F Y.val|)
  simp only [← mul_assoc, Real.mul_self_sqrt (hw _), mul_pow, sq_abs, Real.sq_sqrt (hw _)] at hs
  have hS : (∑ Y : Partition d n, w Y) = 1 := by
    simpa only [expect, mul_one] using (expect_unif_one (n := n) hd)
  rw [hS, one_mul] at hs
  change (expect (n := n) (unif d) (fun L => |F L|))^2 ≤ expect (n := n) (unif d) (fun L => (F L)^2) at hs
  have hnon : 0 ≤ expect (n := n) (unif d) (fun L => |F L|) :=
    Finset.sum_nonneg (fun Y _ => mul_nonneg (uniform_mass_nonneg Y) (abs_nonneg _))
  simpa only [Real.sqrt_sq hnon] using Real.sqrt_le_sqrt hs

private def normalizer (w n : ℕ) : ℝ := (n : ℝ)^((w : ℝ)/2)

private lemma normalizer_sq (w n : ℕ) : normalizer w n ^ 2 = (n : ℝ)^w := by
  unfold normalizer
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
    show (w : ℝ)/2*2 = w by ring, Real.rpow_natCast]

private lemma centered_uniformZero (C : ℝ) (f : ℕ → ℕ) (hf : Diverges f) (L : YoungDiagram) :
    UniformZero C f (fun d n => expect (n := n) (unif d) (fun Y =>
      |(sharp L Y - expect (n := n) (unif d) (sharp L)) / normalizer (observableWeight L) n|)) := by
  obtain ⟨K, hK, h⟩ := uniform_sharp_variance_bound C L
  refine ((uniformZero_of_bound C f hf K hK h).sqrt).mono ?_
  intro d n hd hn hscale
  refine (expect_abs_le_sqrt hd _).trans_eq ?_
  congr 1
  rw [show (fun Y => ((sharp L Y - expect (n := n) (unif d) (sharp L)) /
        normalizer (observableWeight L) n)^2) =
      (fun Y => (1 / (n : ℝ)^observableWeight L) *
        (sharp L Y - expect (n := n) (unif d) (sharp L))^2) by
    funext Y
    rw [div_pow, normalizer_sq]
    ring, expect_mul_unif, schurVariance]
  ring

private lemma mean_normalized_bound (C : ℝ) (L : YoungDiagram) (d n : ℕ)
    (hd : 0 < d) (hn : 0 < n) (hscale : (n : ℝ) ≤ C*(d : ℝ)^2) :
    |expect (n := n) (unif d) (sharp L) / normalizer (observableWeight L) n| ≤
      (max 1 C)^((L.card-L.colLen 0 : ℕ) : ℝ) := by
  let t := L.card - L.colLen 0
  let E := expect (n := n) (unif d) (sharp L)
  let z := normalizer (observableWeight L) n
  have hnR : 0 < (n : ℝ) := by positivity
  have hdR : 0 < (d : ℝ) := by positivity
  have hz : 0 < z := Real.rpow_pos_of_pos hnR _
  have he : E = falling n L.card / (d : ℝ)^t := expect_sharp hd L
  have hnn : 0 ≤ E := by rw [he]; unfold falling; positivity
  rw [show |E/z| = E/z from abs_of_nonneg (div_nonneg hnn hz.le), he]
  have hcast : (L.card : ℝ) = (observableWeight L : ℝ)/2 + (t : ℝ)/2 := by
    simp only [t, Nat.cast_sub (BoundaryCharacters.col_le_card L), observableWeight, Nat.cast_add]
    ring
  have hp : (n : ℝ)^L.card = z * (n : ℝ)^((t : ℝ)/2) := by
    rw [← Real.rpow_natCast, hcast, Real.rpow_add hnR]
    rfl
  have hC : 1 ≤ max 1 C := le_max_left _ _
  have hsc : (n : ℝ) ≤ max 1 C * (d : ℝ)^2 := hscale.trans
    (mul_le_mul_of_nonneg_right (le_max_right 1 C) (by positivity))
  have hpow : (n : ℝ)^((t : ℝ)/2) ≤ (max 1 C)^((t : ℝ)/2) * (d : ℝ)^t := by
    have h := Real.rpow_le_rpow hnR.le hsc (show 0 ≤ (t : ℝ)/2 by positivity)
    rwa [Real.mul_rpow (by positivity : 0 ≤ max 1 C) (by positivity : 0 ≤ (d : ℝ)^2),
      ← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_mul hdR.le, Nat.cast_ofNat,
      show (2 : ℝ)*((t : ℝ)/2) = t by ring, Real.rpow_natCast] at h
  have hCpow : (max 1 C)^((t : ℝ)/2) ≤ (max 1 C)^(t : ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le hC
    linarith [show (0 : ℝ) ≤ t by positivity]
  calc
    _ ≤ ((n : ℝ)^L.card / (d : ℝ)^t) / z := by
      gcongr
      unfold falling
      exact_mod_cast Nat.descFactorial_le_pow n L.card
    _ = (n : ℝ)^((t : ℝ)/2) / (d : ℝ)^t := by rw [hp]; field_simp
    _ ≤ _ := (div_le_iff₀ (by positivity)).2 (hpow.trans (mul_le_mul_of_nonneg_right hCpow (by positivity)))

end BoundaryConvergence

namespace BoundaryConvergence
open BoundaryCharacters BoundaryComposition BoundaryMoment

private lemma sharp_lower_uniformZero (C : ℝ) (f : ℕ → ℕ) (hf : Diverges f)
    (k : ℕ) (L : YoungDiagram) (hL : observableWeight L ≤ k) :
    UniformZero C f (fun d n => expect (n := n) (unif d) (fun Y => |sharp L Y / normalizer (k+1) n|)) := by
  let K := (max 1 C)^((L.card-L.colLen 0 : ℕ) : ℝ)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hmeanSmall : UniformZero C f (fun d n => K / Real.sqrt n) := by
    have h := uniformZero_of_bound C f hf (F := fun _ n => (1 : ℝ)/n) 1 (by norm_num)
      (fun d n hd hn hsc => by rw [one_mul]; exact le_add_of_nonneg_right (by positivity))
    apply (h.sqrt.scale K hK).mono
    intro d n hd hn hs
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, mul_one_div]
  refine ((centered_uniformZero C f hf L).add hmeanSmall).mono ?_
  intro d n hd hn hscale
  let z := normalizer (observableWeight L) n
  let Z := normalizer (k+1) n
  let E := expect (n := n) (unif d) (sharp L)
  have hnR : 0 < (n : ℝ) := by positivity
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hz : 0 < z := Real.rpow_pos_of_pos hnR _
  have hs : 0 < Real.sqrt (n : ℝ) := by positivity
  have hZ : z * Real.sqrt n ≤ Z := by
    unfold z Z normalizer
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hnR]
    apply Real.rpow_le_rpow_of_exponent_le hn1
    push_cast
    have h : (observableWeight L : ℝ) ≤ k := by exact_mod_cast hL
    linarith only [h]
  have hratio : 1 / Z ≤ 1 / (z * Real.sqrt n) := one_div_le_one_div_of_le (mul_pos hz hs) hZ
  have hZpos : 0 < Z := (mul_pos hz hs).trans_le hZ
  have hmean := mean_normalized_bound C L d n hd hn hscale
  have hpoint (Y : YoungDiagram) : |sharp L Y / Z| ≤ |(sharp L Y - E) / z| + K / Real.sqrt n := by
    have hS : 1 ≤ Real.sqrt (n : ℝ) := by simpa using Real.sqrt_le_sqrt hn1
    have hZ' : z ≤ Z := (le_mul_of_one_le_right hz.le hS).trans hZ
    have h1 : |(sharp L Y - E) / Z| ≤ |(sharp L Y - E) / z| := by
      rw [abs_div, abs_of_pos hZpos, abs_div, abs_of_pos hz]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hz hZ'
    have h2 : |E / Z| ≤ K / Real.sqrt n := by
      calc
        _ = |E| * (1 / Z) := by rw [abs_div, abs_of_pos hZpos, div_eq_mul_one_div]
        _ ≤ |E| * (1 / (z * Real.sqrt n)) := mul_le_mul_of_nonneg_left hratio (abs_nonneg _)
        _ = |E/z| / Real.sqrt n := by rw [abs_div, abs_of_pos hz]; ring
        _ ≤ _ := div_le_div_of_nonneg_right hmean hs.le
    calc
      _ ≤ |(sharp L Y - E) / Z| + |E / Z| := by
        have hsum : (sharp L Y-E)/Z + E/Z = sharp L Y / Z := by ring
        rw [← hsum]
        exact abs_add_le _ _
      _ ≤ _ := add_le_add h1 h2
  exact (expect_mono_unif hpoint).trans_eq (by
    unfold expect
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hW : (∑ Y : Partition d n, swSpectrum (unif d) Y) = 1 := by
      simpa only [expect, mul_one] using (expect_unif_one (n := n) hd)
    rw [hW, one_mul]
    rfl)

private lemma remainder_uniformZero (C : ℝ) (f : ℕ → ℕ) (hf : Diverges f)
    (k : ℕ) (a : YoungDiagram →₀ ℚ) (ha : ∀ L ∈ a.support, observableWeight L ≤ k) :
    UniformZero C f (fun d n => expect (n := n) (unif d) (fun Y => |observable a Y / normalizer (k+1) n|)) := by
  refine (UniformZero.sum a.support
    (fun L d n => |(a L : ℝ)| * expect (n := n) (unif d) (fun Y => |sharp L Y / normalizer (k+1) n|))
    (fun L hL => (sharp_lower_uniformZero C f hf k L (ha L hL)).scale _ (abs_nonneg _))).mono ?_
  intro d n hd hn hs
  rw [← Finset.sum_congr rfl (fun L (_ : L ∈ a.support) => expect_mul_unif (d := d) (n := n) |(a L : ℝ)|
      (fun Y => |sharp L Y / normalizer (k+1) n|)), ← expect_sum_unif]
  apply expect_mono_unif
  intro Y
  rw [observable, Finsupp.sum, Finset.sum_div]
  simpa only [mul_div_assoc, abs_mul] using
    Finset.abs_sum_le_sum_abs (fun L => (a L : ℝ) * sharp L Y / normalizer (k+1) n) a.support

private lemma leading_uniformZero (C : ℝ) (f : ℕ → ℕ) (hf : Diverges f) (k : ℕ) :
    UniformZero C f (fun d n => expect (n := n) (unif d) (fun Y =>
      |(leading k Y - expect (n := n) (unif d) (leading k)) / normalizer (k+1) n|)) := by
  let S := leadingTerms k
  let c := leadingCoeff k
  have hU := UniformZero.sum S
    (fun L d n => |c L| * expect (n := n) (unif d) (fun Y =>
      |(sharp L Y - expect (n := n) (unif d) (sharp L)) / normalizer (k+1) n|)) (by
        intro L hL
        have he : observableWeight L = k+1 := (Finset.mem_filter.mp hL).2
        simpa only [he] using ((centered_uniformZero C f hf L).scale |c L| (abs_nonneg _)))
  refine hU.mono ?_
  intro d n hd hn hscale
  rw [← Finset.sum_congr rfl (fun L (_ : L ∈ S) => expect_mul_unif (d := d) (n := n) |c L|
    (fun Y => |(sharp L Y - expect (n := n) (unif d) (sharp L)) / normalizer (k+1) n|)),
    ← expect_sum_unif]
  apply expect_mono_unif
  intro Y
  change |((∑ L ∈ S, c L * sharp L Y) - expect (n := n) (unif d)
    (fun Y => ∑ L ∈ S, c L * sharp L Y)) / normalizer (k+1) n| ≤ _
  rw [expect_sum_unif]
  simp_rw [expect_mul_unif]
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  simp_rw [← mul_sub, mul_div_assoc]
  simpa only [abs_mul] using Finset.abs_sum_le_sum_abs
    (fun L => c L * ((sharp L Y - expect (n := n) (unif d) (sharp L)) / normalizer (k+1) n)) S

private lemma deterministic_uniformZero (C : ℝ) (f : ℕ → ℕ) (hf : Diverges f) (k : ℕ) (hk : 1 ≤ k) :
    UniformZero C f (fun d n => |fallingBiane k n d / normalizer (k+1) n -
      bianeMoment k n d / Real.sqrt n|) := by
  obtain ⟨K, hK, h⟩ := biane_mean_error hk C
  refine uniformZero_of_bound C f hf K hK ?_
  intro d n hd hn hscale
  have he : normalizer (k+1) n = (n : ℝ)^((k+1 : ℝ)/2) := by simp [normalizer]
  rw [he]
  exact (h d n hd hn hscale).trans (by
    rw [mul_add, mul_one_div]
    exact le_add_of_nonneg_right (by positivity))

private lemma qTilde_abs_le {d n k : ℕ} (hd : 0 < d) (hn : 0 < n) (hk : 1 ≤ k)
    (a : YoungDiagram →₀ ℚ)
    (ha : ∀ L : YoungDiagram, tildePower (k+1) L / (k+1 : ℝ) = leading k L + observable a L) :
    expect (n := n) (unif d) (fun Y => |qTilde k n d Y / Real.sqrt n|) ≤
      (expect (n := n) (unif d) (fun Y =>
        |(leading k Y - expect (n := n) (unif d) (leading k)) / normalizer (k+1) n|) +
       expect (n := n) (unif d) (fun Y => |observable a Y / normalizer (k+1) n|)) +
      |fallingBiane k n d / normalizer (k+1) n - bianeMoment k n d / Real.sqrt n| := by
  let E := expect (n := n) (unif d) (leading k)
  let Z := normalizer (k+1) n
  let B := bianeMoment k n d / Real.sqrt n
  have hm : E = fallingBiane k n d := expect_leading k hk (expect_sharp hd)
  have hnR : 0 < (n : ℝ) := by positivity
  have hZ : Z = (n : ℝ)^((k : ℝ)/2) * Real.sqrt n := by
    unfold Z normalizer
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hnR]
    push_cast
    ring_nf
  have he (Y : YoungDiagram) : qTilde k n d Y / Real.sqrt n =
      ((leading k Y - E)/Z + observable a Y / Z) + (fallingBiane k n d / Z - B) := by
    rw [← hm, qTilde, sub_div]
    change tildePower (k+1) Y / ((k+1 : ℝ)*(n : ℝ)^((k : ℝ)/2)) / Real.sqrt n - B = _
    rw [div_div, mul_assoc, ← hZ, ← div_div, ha]
    ring
  calc
    _ ≤ expect (n := n) (unif d) (fun Y =>
        (|(leading k Y - E)/Z| + |observable a Y / Z|) + |fallingBiane k n d / Z - B|) := by
      apply expect_mono_unif
      intro Y
      rw [he]
      exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ = _ := by
      unfold expect
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      have hW : (∑ Y : Partition d n, swSpectrum (unif d) Y) = 1 := by
        simpa only [expect, mul_one] using (expect_unif_one (n := n) hd)
      rw [hW, one_mul]
      rfl

private lemma uniform_boundary (C : ℝ) (f : ℕ → ℕ) (hf : Diverges f) (k : ℕ) (hk : 1 ≤ k) :
    UniformZero C f (fun d n => expect (n := n) (unif d) (fun Y => |qTilde k n d Y / Real.sqrt n|)) := by
  obtain ⟨a, hs, ha⟩ := boundary_expansion k hk
  exact (((leading_uniformZero C f hf k).add (remainder_uniformZero C f hf k a hs)).add
    (deterministic_uniformZero C f hf k hk)).mono (fun _ _ hd hn _ => qTilde_abs_le hd hn hk a ha)

end BoundaryConvergence

/-- Quantum Spectrum Testing, Lemma 7.6. -/
theorem solution (C : ℝ) (_hC : 0 < C) (f : ℕ → ℕ) (hf : Diverges f)
    (k : ℕ) (hk : 1 ≤ k) :
    ∀ epsilon : ℝ, 0 < epsilon → ∃ d0 : ℕ, 2 ≤ d0 ∧
      ∀ d : ℕ, d0 ≤ d → ∀ n : ℕ, 0 < n → f d ≤ n → (n : ℝ) ≤ C*d^2 →
        expect (n := n) (unif d) (fun lambda => |qTilde k n d lambda / Real.sqrt n|) ≤ epsilon := by
  exact BoundaryConvergence.uniform_boundary C f hf k hk
