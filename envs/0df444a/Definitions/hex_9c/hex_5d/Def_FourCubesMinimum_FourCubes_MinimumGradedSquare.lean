-- Prove2me | Definitions.hex_9c.hex_5d.Def_FourCubesMinimum_FourCubes_MinimumGradedSquare
-- name    : FourCubesMinimum_FourCubes_MinimumGradedSquare
-- status  : Definition
-- author  : @mandolin
-- created : 2026-12-13T22:16:52.40872+00:00
-- url     : https://prove2.me/theorems/9c5d77c8-09f6-57e0-a170-b7e7c4b40bfd
-- title:
--   Graded intersection ring and cotangent table
-- statement:
--   Use seven grades, six tracking the corresponding e and y variables and one tracking the remaining variables. Define the cleared shifted numerators and the polynomial generators for the intermediate field. Supporting lemmas establish closure of the actual intersection under homogeneous components. Define the slice map at y=0, the origin ideal and linear part modulo its square, the component projection, and the cotangent table of six exceptional functions and five joining lines with their multidegrees. These are the objects used for the later dimension lower bound.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumGradedSquare.lean

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.PiLex
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_f4.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumCotangent
import Definitions.hex_a8.hex_87.Def_FourCubesMinimum_FourCubes_MinimumIntersection

set_option autoImplicit false


namespace FourCubes.Minimum

section GradedSquare

variable {K A Γ : Type*} [Field K] [CommRing A] [Algebra K A] [AddMonoid Γ]





end GradedSquare

/-- The first six grades track corresponding e and y variables; the
seventh tracks y and Z. -/
def minimumVariableWeight : TestVariable → (Fin 7 → ℕ)
  | .inl j => fun k => if k.val = j.val then 1 else 0
  | .inr (.inl j) => fun k => if k.val = j.val ∨ k.val = 6 then 1 else 0
  | .inr (.inr _) => fun k => if k.val = 6 then 1 else 0

open MvPolynomial







/-- L times the shifted coordinate U, expressed in the original variables. -/
noncomputable def minimumShiftedNumerator {K : Type*} [Field K]
    (ω : K) (k : Fin 3) : MvPolynomial TestVariable K :=
  (∏ j : Fin 6, X (.inl j)) * X (.inr (.inr k)) +
    ∑ j : Fin 6, (∏ l ∈ Finset.univ.erase j, X (.inl l)) *
      (C (basePointCoordinate ω j k) * X (.inr (.inl j)))

theorem minimumShiftedNumerator_image {K F : Type*} [Field K] [Field F] [Algebra K F]
    (ω : K) (includePoly : MvPolynomial TestVariable K →ₐ[K] F)
    (hinj : Function.Injective includePoly) (k : Fin 3) :
    includePoly (minimumShiftedNumerator ω k) =
      (∏ j : Fin 6, includePoly (X (.inl j))) * minimumShiftedCoordinate ω includePoly k := by
  have hC (a : K) : includePoly (C a) = algebraMap K F a := includePoly.commutes a
  simp only [minimumShiftedNumerator, minimumShiftedCoordinate, map_add, map_mul, map_prod,
    map_sum, hC, mul_add]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hE : includePoly (X (.inl j)) ≠ 0 :=
    (map_ne_zero_iff includePoly hinj).mpr (X_ne_zero _)
  rw [← Finset.prod_erase_mul Finset.univ (fun l : Fin 6 => includePoly (X (.inl l))) hj]
  field_simp


theorem minimumShiftedNumerator_homogeneous {K : Type*} [Field K]
    (ω : K) (k : Fin 3) :
    (minimumShiftedNumerator ω k).IsWeightedHomogeneous minimumVariableWeight
      ((∑ j : Fin 6, minimumVariableWeight (.inl j)) +
        minimumVariableWeight (.inr (.inr k))) := by
  unfold minimumShiftedNumerator
  have hprod (s : Finset (Fin 6)) :
      (∏ j ∈ s, (X (.inl j) : MvPolynomial TestVariable K)).IsWeightedHomogeneous
        minimumVariableWeight (∑ j ∈ s, minimumVariableWeight (.inl j)) :=
    IsWeightedHomogeneous.prod s _ _ fun j _ => isWeightedHomogeneous_X (R := K) minimumVariableWeight (.inl j)
  refine ((hprod Finset.univ).mul (isWeightedHomogeneous_X (R := K) minimumVariableWeight (.inr (.inr k)))).add ?_
  apply IsWeightedHomogeneous.sum
  intro j hj
  have hgrade : minimumVariableWeight (.inr (.inl j)) =
      minimumVariableWeight (.inl j) + minimumVariableWeight (.inr (.inr k)) := by
    funext l
    by_cases h : l.val = j.val
    · have hl : j.val ≠ 6 := by omega
      simp [minimumVariableWeight, h, hl]
    · simp [minimumVariableWeight, h]
  have hs : (∑ l ∈ Finset.univ.erase j, minimumVariableWeight (.inl l)) +
      minimumVariableWeight (.inr (.inl j)) =
        (∑ l : Fin 6, minimumVariableWeight (.inl l)) + minimumVariableWeight (.inr (.inr k)) := by
    rw [hgrade, ← add_assoc, Finset.sum_erase_add _ _ hj]
  rw [← hs]
  exact (hprod (Finset.univ.erase j)).mul
    ((isWeightedHomogeneous_X (R := K) minimumVariableWeight (.inr (.inl j))).C_mul _)

/-- Clearing L gives the same intermediate field, now generated entirely
by images of polynomials. -/
theorem minimum_field_eq_adjoin_numerators {K F : Type*} [Field K] [Field F] [Algebra K F]
    (ω : K) (includePoly : MvPolynomial TestVariable K →ₐ[K] F)
    (hinj : Function.Injective includePoly) :
    IntermediateField.adjoin K
      (Set.range (fun j : Fin 6 => includePoly (X (.inl j))) ∪
        Set.range (minimumShiftedCoordinate ω includePoly)) =
    IntermediateField.adjoin K
      (Set.range (fun j : Fin 6 => includePoly (X (.inl j))) ∪
        Set.range (fun k : Fin 3 => includePoly (minimumShiftedNumerator ω k))) := by
  let E (j : Fin 6) := includePoly (X (.inl j))
  let left := IntermediateField.adjoin K
    (Set.range E ∪ Set.range (minimumShiftedCoordinate ω includePoly))
  let right := IntermediateField.adjoin K
    (Set.range E ∪ Set.range (fun k : Fin 3 => includePoly (minimumShiftedNumerator ω k)))
  have heL (j : Fin 6) : E j ∈ left := IntermediateField.subset_adjoin _ _ (Or.inl ⟨j, rfl⟩)
  have heR (j : Fin 6) : E j ∈ right := IntermediateField.subset_adjoin _ _ (Or.inl ⟨j, rfl⟩)
  have hL : (∏ j : Fin 6, E j) ≠ 0 := Finset.prod_ne_zero_iff.mpr
    fun j _ => (map_ne_zero_iff includePoly hinj).mpr (X_ne_zero _)
  apply le_antisymm <;> apply IntermediateField.adjoin_le_iff.mpr
  · rintro x (⟨j, rfl⟩ | ⟨k, rfl⟩)
    · exact heR j
    · have hmem : includePoly (minimumShiftedNumerator ω k) ∈ right :=
        IntermediateField.subset_adjoin _ _ (Or.inr ⟨k, rfl⟩)
      have heq : minimumShiftedCoordinate ω includePoly k =
          includePoly (minimumShiftedNumerator ω k) / ∏ j : Fin 6, E j := by
        apply (eq_div_iff hL).mpr
        rw [mul_comm]
        exact (minimumShiftedNumerator_image ω includePoly hinj k).symm
      rw [heq]
      exact right.div_mem hmem (prod_mem fun j _ => heR j)
  · rintro x (⟨j, rfl⟩ | ⟨k, rfl⟩)
    · exact heL j
    · change includePoly (minimumShiftedNumerator ω k) ∈ left
      rw [minimumShiftedNumerator_image ω includePoly hinj k]
      exact left.mul_mem (prod_mem fun j _ => heL j)
        (IntermediateField.subset_adjoin _ _ (Or.inr ⟨k, rfl⟩))


/-- The polynomial algebra generated by homogeneous elements contains the
homogeneous components of each of its elements. -/
theorem homogeneous_adjoin_component_mem {K σ Γ : Type*} [Field K] [AddCommMonoid Γ]
    (w : σ → Γ) (generators : Set (MvPolynomial σ K))
    (hgen : ∀ g ∈ generators, ∃ d, g.IsWeightedHomogeneous w d)
    {p : MvPolynomial σ K} (hp : p ∈ Algebra.adjoin K generators) (d : Γ) :
    weightedHomogeneousComponent w d p ∈ Algebra.adjoin K generators := by
  classical
  let S := Algebra.adjoin K generators
  have select {q : MvPolynomial σ K} {e : Γ} (hq : q ∈ S)
      (hh : q.IsWeightedHomogeneous w e) (k : Γ) :
      weightedHomogeneousComponent w k q ∈ S := by
    by_cases h : k = e
    · subst k
      rwa [hh.weightedHomogeneousComponent_same]
    · rw [hh.weightedHomogeneousComponent_ne k h]
      exact S.zero_mem
  have all : ∀ k, weightedHomogeneousComponent w k p ∈ S := by
    induction hp using Algebra.adjoin_induction with
    | mem g hg =>
      obtain ⟨e, he⟩ := hgen g hg
      exact select (Algebra.subset_adjoin hg) he
    | algebraMap r =>
      exact select (S.algebraMap_mem r) (isWeightedHomogeneous_C w r)
    | add a b ha hb ihA ihB =>
      intro k
      rw [map_add]
      exact S.add_mem (ihA k) (ihB k)
    | mul a b ha hb ihA ihB =>
      intro k
      have fa := weightedHomogeneousComponent_finsupp (w := w) (φ := a)
      have fb := weightedHomogeneousComponent_finsupp (w := w) (φ := b)
      have ea := sum_weightedHomogeneousComponent w (φ := a)
      have eb := sum_weightedHomogeneousComponent w (φ := b)
      rw [finsum_eq_sum _ fa] at ea
      rw [finsum_eq_sum _ fb] at eb
      have hexpand : weightedHomogeneousComponent w k (a*b) =
          ∑ i ∈ fa.toFinset, ∑ j ∈ fb.toFinset, weightedHomogeneousComponent w k
            (weightedHomogeneousComponent w i a * weightedHomogeneousComponent w j b) := by
        conv_lhs => rw [← ea, ← eb]
        simp_rw [Finset.sum_mul, Finset.mul_sum, map_sum]
      rw [hexpand]
      exact sum_mem fun i _ => sum_mem fun j _ => select
        (S.mul_mem (ihA i) (ihB j))
        ((weightedHomogeneousComponent_isWeightedHomogeneous i a).mul
          (weightedHomogeneousComponent_isWeightedHomogeneous j b)) k
  exact all d

/-- The polynomial algebra used before taking fractions in Section 3. -/
noncomputable def minimumPolynomialGenerators {K : Type*} [Field K] (ω : K) :
    Set (MvPolynomial TestVariable K) :=
  Set.range (fun j : Fin 6 => X (.inl j)) ∪ Set.range (minimumShiftedNumerator ω)

theorem minimum_generated_component_mem {K : Type*} [Field K] (ω : K)
    {p : MvPolynomial TestVariable K} (hp : p ∈ Algebra.adjoin K (minimumPolynomialGenerators ω))
    (d : Fin 7 → ℕ) :
    weightedHomogeneousComponent minimumVariableWeight d p ∈
      Algebra.adjoin K (minimumPolynomialGenerators ω) := by
  apply homogeneous_adjoin_component_mem _ _ ?_ hp
  rintro g (⟨i, rfl⟩ | ⟨k, rfl⟩)
  · exact ⟨_, isWeightedHomogeneous_X (R := K) minimumVariableWeight (.inl i)⟩
  · exact ⟨_, minimumShiftedNumerator_homogeneous ω k⟩


/-- Every member of the actual intersection has a denominator certificate
in the polynomial algebra whose components are already known to stay there. -/
theorem minimum_intersection_fraction_certificate {K F : Type*} [Field K] [Field F]
    [Algebra K F] (ω : K) (includePoly : MvPolynomial TestVariable K →ₐ[K] F)
    (hinj : Function.Injective includePoly) {p : MvPolynomial TestVariable K}
    (hp : p ∈ minimumIntersection ω includePoly) :
    ∃ a b : MvPolynomial TestVariable K,
      a ∈ Algebra.adjoin K (minimumPolynomialGenerators ω) ∧
      b ∈ Algebra.adjoin K (minimumPolynomialGenerators ω) ∧ b ≠ 0 ∧ p * b = a := by
  let S := Algebra.adjoin K (minimumPolynomialGenerators ω)
  by_cases hzero : p = 0
  · subst p
    exact ⟨0, 1, S.zero_mem, S.one_mem, one_ne_zero, zero_mul _⟩
  have himage : includePoly '' minimumPolynomialGenerators ω =
      Set.range (fun j : Fin 6 => includePoly (X (.inl j))) ∪
        Set.range (fun k : Fin 3 => includePoly (minimumShiftedNumerator ω k)) := by
    ext x
    constructor
    · rintro ⟨y, (⟨j, rfl⟩ | ⟨k, rfl⟩), rfl⟩
      · exact Or.inl ⟨j, rfl⟩
      · exact Or.inr ⟨k, rfl⟩
    · rintro (⟨j, rfl⟩ | ⟨k, rfl⟩)
      · exact ⟨_, Or.inl ⟨j, rfl⟩, rfl⟩
      · exact ⟨_, Or.inr ⟨k, rfl⟩, rfl⟩
  change includePoly p ∈ IntermediateField.adjoin K
    (Set.range (fun j : Fin 6 => includePoly (X (.inl j))) ∪
      Set.range (minimumShiftedCoordinate ω includePoly)) at hp
  rw [minimum_field_eq_adjoin_numerators ω includePoly hinj, ← himage,
    IntermediateField.mem_adjoin_iff_div, Algebra.adjoin_image] at hp
  obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab⟩ := hp
  change includePoly p = includePoly a / includePoly b at hab
  have hbne : includePoly b ≠ 0 := by
    intro h
    rw [h, div_zero] at hab
    exact (map_ne_zero_iff includePoly hinj).mpr hzero hab
  refine ⟨a, b, ha, hb, (map_ne_zero_iff includePoly hinj).mp hbne, hinj ?_⟩
  rw [map_mul]
  exact (eq_div_iff hbne).mp hab


/-- If the components of a denominator and a product lie in a subfield,
extract the numerator's components in descending order. At the largest
degree only one pair can contribute, so division recovers that component. -/
theorem components_of_product_left_mem {K F σ Γ : Type*}
    [Field K] [Field F] [Algebra K F] [AddCommMonoid Γ] [LinearOrder Γ]
    (strictAdd : ∀ {a b : Γ}, a < b → ∀ c : Γ, a + c < b + c)
    (w : σ → Γ) (source : MvPolynomial σ K →ₐ[K] F) (S : IntermediateField K F)
    (f g : Γ → MvPolynomial σ K) (hsf : ∀ i, (f i).IsWeightedHomogeneous w i)
    (hsg : ∀ i, (g i).IsWeightedHomogeneous w i)
    (s t : Finset Γ) (top : Γ) (htop : top ∈ t) (hmax : ∀ j ∈ t, j ≤ top)
    (hgTop : source (g top) ≠ 0)
    (hg : ∀ j ∈ t, source (g j) ∈ S)
    (hprod : ∀ d, source (weightedHomogeneousComponent w d
      ((∑ i ∈ s, f i) * (∑ j ∈ t, g j))) ∈ S) :
    ∀ i ∈ s, source (f i) ∈ S := by
  classical
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert m s hlt ih =>
    have hm : m ∉ s := fun h => (lt_irrefl m) (hlt m h)
    have expand (d : Γ) : weightedHomogeneousComponent w d
        ((∑ i ∈ insert m s, f i) * (∑ j ∈ t, g j)) =
        weightedHomogeneousComponent w d ((∑ i ∈ s, f i) * (∑ j ∈ t, g j)) +
          ∑ j ∈ t, weightedHomogeneousComponent w d (f m * g j) := by
      rw [Finset.sum_insert hm, add_mul, map_add, Finset.mul_sum, map_sum, add_comm]
    have hsmall : weightedHomogeneousComponent w (m + top)
        ((∑ i ∈ s, f i) * (∑ j ∈ t, g j)) = 0 := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, map_sum]
      apply Finset.sum_eq_zero
      intro i hi
      apply Finset.sum_eq_zero
      intro j hj
      have hle : i + j ≤ i + top := by
        rcases (hmax j hj).lt_or_eq with h | rfl
        · simpa only [add_comm i] using (strictAdd h i).le
        · exact le_rfl
      exact ((hsf i).mul (hsg j)).weightedHomogeneousComponent_ne _ (hlt i hi |>
        (fun h => (hle.trans_lt (strictAdd h top)).ne.symm))
    have htopSum : (∑ j ∈ t, weightedHomogeneousComponent w (m + top) (f m * g j)) =
        f m * g top := by
      rw [Finset.sum_eq_single top]
      · exact ((hsf m).mul (hsg top)).weightedHomogeneousComponent_same
      · intro j hj hne
        have hlt := lt_of_le_of_ne (hmax j hj) hne
        apply ((hsf m).mul (hsg j)).weightedHomogeneousComponent_ne
        simpa only [add_comm m] using (strictAdd hlt m).ne.symm
      · exact fun h => (h htop).elim
    have hhit := hprod (m + top)
    rw [expand, hsmall, zero_add, htopSum, map_mul] at hhit
    have hfm : source (f m) ∈ S := by
      have hdiv := S.div_mem hhit (hg top htop)
      rwa [mul_div_cancel_right₀ _ hgTop] at hdiv
    have hrest (d : Γ) : source (weightedHomogeneousComponent w d
        ((∑ i ∈ s, f i) * (∑ j ∈ t, g j))) ∈ S := by
      have hsum : source (∑ j ∈ t, weightedHomogeneousComponent w d (f m * g j)) ∈ S := by
        rw [map_sum]
        apply sum_mem
        intro j hj
        by_cases hd : d = m + j
        · subst d
          rw [((hsf m).mul (hsg j)).weightedHomogeneousComponent_same, map_mul]
          exact S.mul_mem hfm (hg j hj)
        · rw [((hsf m).mul (hsg j)).weightedHomogeneousComponent_ne _ hd, map_zero]
          exact S.zero_mem
      have h := hprod d
      rw [expand, map_add] at h
      simpa only [add_sub_cancel_right] using S.sub_mem h hsum
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hfm
    · exact ih hrest i hi


/-- The actual intersection remains closed under all seven-degree projections. -/
theorem minimum_intersection_component_mem {K F : Type*} [Field K] [Field F] [Algebra K F]
    (ω : K) (includePoly : MvPolynomial TestVariable K →ₐ[K] F)
    (hinj : Function.Injective includePoly) {p : MvPolynomial TestVariable K}
    (hp : p ∈ minimumIntersection ω includePoly) (d : Fin 7 → ℕ) :
    weightedHomogeneousComponent minimumVariableWeight d p ∈ minimumIntersection ω includePoly := by
  classical
  let order : LinearOrder (Fin 7 → ℕ) :=
    LinearOrder.lift' (toLex : (Fin 7 → ℕ) → Lex (Fin 7 → ℕ))
      (toLex : (Fin 7 → ℕ) ≃ Lex (Fin 7 → ℕ)).injective
  letI : LinearOrder (Fin 7 → ℕ) := order
  have hstrict {x y : Fin 7 → ℕ} (h : @LT.lt _ order.toLT x y) (z : Fin 7 → ℕ) :
      @LT.lt _ order.toLT (x + z) (y + z) := by
    change Pi.Lex (· < ·) (· < ·) x y at h
    change Pi.Lex (· < ·) (· < ·) (x+z) (y+z)
    obtain ⟨i, hi, hxy⟩ := h
    exact ⟨i, fun j hj => congrArg (· + z j) (hi j hj), Nat.add_lt_add_right hxy _⟩
  let S := IntermediateField.adjoin K
    (Set.range (fun j : Fin 6 => includePoly (X (.inl j))) ∪
      Set.range (minimumShiftedCoordinate ω includePoly))
  have hsub : Algebra.adjoin K (minimumPolynomialGenerators ω) ≤ S.toSubalgebra.comap includePoly := by
    apply Algebra.adjoin_le
    rintro x (⟨j, rfl⟩ | ⟨k, rfl⟩)
    · exact minimum_e_mem_intersection ω includePoly j
    · change includePoly (minimumShiftedNumerator ω k) ∈ S
      rw [minimumShiftedNumerator_image ω includePoly hinj k]
      exact S.mul_mem (prod_mem fun j _ => IntermediateField.subset_adjoin _ _ (Or.inl ⟨j, rfl⟩))
        (IntermediateField.subset_adjoin _ _ (Or.inr ⟨k, rfl⟩))
  obtain ⟨a, b, ha, hb, hbne, hab⟩ := minimum_intersection_fraction_certificate ω includePoly hinj hp
  let f := fun i => weightedHomogeneousComponent minimumVariableWeight i p
  let g := fun i => weightedHomogeneousComponent minimumVariableWeight i b
  have fs : f.HasFiniteSupport := weightedHomogeneousComponent_finsupp p
  have gs : g.HasFiniteSupport := weightedHomogeneousComponent_finsupp b
  have ef : (∑ i ∈ fs.toFinset, f i) = p := by
    have h : (∑ᶠ i, f i) = p := sum_weightedHomogeneousComponent minimumVariableWeight p
    rwa [finsum_eq_sum _ fs] at h
  have eg : (∑ i ∈ gs.toFinset, g i) = b := by
    have h : (∑ᶠ i, g i) = b := sum_weightedHomogeneousComponent minimumVariableWeight b
    rwa [finsum_eq_sum _ gs] at h
  have hgs : gs.toFinset.Nonempty := by
    by_contra h
    exact hbne (by simpa [Finset.not_nonempty_iff_eq_empty.mp h] using eg.symm)
  let top := gs.toFinset.max' hgs
  have hm : top ∈ gs.toFinset := gs.toFinset.max'_mem hgs
  have hmax (i) (hi : i ∈ gs.toFinset) : @LE.le _ order.toLE i top := gs.toFinset.le_max' i hi
  have hgTop : includePoly (g top) ≠ 0 :=
    (map_ne_zero_iff includePoly hinj).mpr (gs.mem_toFinset.mp hm)
  have hmemG (i) (_ : i ∈ gs.toFinset) : includePoly (g i) ∈ S :=
    hsub (minimum_generated_component_mem ω hb i)
  have hprod (i) : includePoly (weightedHomogeneousComponent minimumVariableWeight i
      ((∑ j ∈ fs.toFinset, f j) * (∑ j ∈ gs.toFinset, g j))) ∈ S := by
    rw [ef, eg, hab]
    exact hsub (minimum_generated_component_mem ω ha i)
  change includePoly (f d) ∈ S
  by_cases hd : d ∈ fs.toFinset
  · exact components_of_product_left_mem hstrict minimumVariableWeight includePoly S f g
      (fun i => weightedHomogeneousComponent_isWeightedHomogeneous i p)
      (fun i => weightedHomogeneousComponent_isWeightedHomogeneous i b)
      fs.toFinset gs.toFinset top hm hmax hgTop hmemG hprod d hd
  · have hzero : f d = 0 := by
      by_contra h
      exact hd (fs.mem_toFinset.mpr h)
    rw [hzero, map_zero]
    exact S.zero_mem












/-- Restrict to y=0 in the shifted coordinates, or equivalently substitute
Z=U and y=0 in the original polynomial. -/
noncomputable def minimumShiftedSliceMap {K F : Type*} [Field K] [Field F] [Algebra K F]
    (ω : K) (includePoly : MvPolynomial TestVariable K →ₐ[K] F) :
    MvPolynomial TestVariable K →ₐ[K] F :=
  aeval (Sum.elim (fun j => includePoly (X (.inl j)))
    (Sum.elim (fun _ => 0) (minimumShiftedCoordinate ω includePoly)))





















section Augmentation

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- Subtract the value at the origin, then pass to the quotient by the
square of the origin ideal. -/
noncomputable def originLinearPart (origin : A →ₐ[K] K) :
    A →ₗ[K] A ⧸ (RingHom.ker origin.toRingHom) ^ 2 :=
  ((RingHom.ker origin.toRingHom) ^ 2).mkQ.restrictScalars K ∘ₗ
    (LinearMap.id - (Algebra.linearMap K A).comp origin.toLinearMap)







end Augmentation

section Intersection

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
    (ω : K) (includePoly : MvPolynomial TestVariable K →ₐ[K] F)

local notation "R₀" => minimumIntersection ω includePoly

/-- The actual origin ideal in the intersection ring. -/
noncomputable def minimumOriginIdeal : Ideal R₀ :=
  RingHom.ker (constantCoeff.comp (Subalgebra.val R₀).toRingHom)




/-- The actual component projection, now internal to the intersection. -/
noncomputable def minimumIntersectionComponent (hinj : Function.Injective includePoly)
    (d : Fin 7 → ℕ) : R₀ →ₗ[K] R₀ where
  toFun p := ⟨weightedHomogeneousComponent minimumVariableWeight d
    (p : MvPolynomial TestVariable K),
    minimum_intersection_component_mem ω includePoly hinj p.property d⟩
  map_add' p q := Subtype.ext (map_add (weightedHomogeneousComponent minimumVariableWeight d)
    (p : MvPolynomial TestVariable K) (q : MvPolynomial TestVariable K))
  map_smul' c p := Subtype.ext (map_smul (weightedHomogeneousComponent minimumVariableWeight d)
    c (p : MvPolynomial TestVariable K))










def minimumJoiningDegree (i j : Fin 6) (k : Fin 7) : ℕ :=
  if k.val = i.val ∨ k.val = j.val then 0 else 1







/-- The six exceptional functions followed by the five joining lines. -/
noncomputable def minimumCotangentTable (hinj : Function.Injective includePoly) :
    Fin 6 ⊕ Fin 5 → R₀
  | .inl i => ⟨X (.inl i), minimum_e_mem_intersection ω includePoly i⟩
  | .inr l => ⟨_, minimum_table_lines_mem_intersection ω includePoly hinj l⟩

def minimumCotangentDegree : Fin 6 ⊕ Fin 5 → (Fin 7 → ℕ)
  | .inl i => minimumVariableWeight (.inl i)
  | .inr l => minimumJoiningDegree (minimumLinePair l).1 (minimumLinePair l).2










end Intersection
end FourCubes.Minimum


