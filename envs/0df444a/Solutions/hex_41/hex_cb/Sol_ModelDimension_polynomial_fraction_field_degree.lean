-- Prove2me | solution 1 for ModelDimension.polynomial_fraction_field_degree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:48:19.226605+00:00
-- url     : https://prove2.me/submissions/9d302d57-98b5-47c2-9d52-cda7d38ed866

import Mathlib
import Definitions.hex_25.hex_b6.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_PolynomialFractionFieldDegree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ModelDimension
open MvPolynomial
namespace ModelDimension
theorem _root_.solution : ∀ (κ K L I : Type) [Field κ] [Field K] [Field L] [Algebra K L] (ψ : κ ≃+* K) (T : I → L), AlgebraicIndependent K T → ∃ φ : FractionRing (MvPolynomial I κ) →+* L, (∀ a, φ (algebraMap (MvPolynomial I κ) _ (MvPolynomial.C a)) = algebraMap K L (ψ a)) ∧ (∀ i, φ (algebraMap (MvPolynomial I κ) _ (MvPolynomial.X i)) = T i) ∧ (letI := φ.toAlgebra; Module.finrank (FractionRing (MvPolynomial I κ)) L) = Module.finrank (IntermediateField.adjoin K (Set.range T)) L := by
  intro κ K L I _ _ _ _ ψ T hT
  let f : κ →+* L := (algebraMap K L).comp ψ.toRingHom
  let ρ : MvPolynomial I κ →+* L := MvPolynomial.eval₂Hom f T
  have hρ : ∀ p, ρ p = MvPolynomial.aeval T (MvPolynomial.map ψ.toRingHom p) := by
    intro p
    simp [ρ, f, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  have hinj : Function.Injective ρ := by
    intro p q h
    rw [hρ, hρ] at h
    exact MvPolynomial.map_injective _ ψ.injective (hT h)
  let φ : FractionRing (MvPolynomial I κ) →+* L := IsFractionRing.lift hinj
  have hφ : ∀ p, φ (algebraMap (MvPolynomial I κ) _ p) = ρ p := IsFractionRing.lift_algebraMap hinj
  refine ⟨φ, fun a => by rw [hφ]; simp [ρ, f], fun i => by rw [hφ]; simp [ρ], ?_⟩
  let S := IntermediateField.adjoin K (Set.range T)
  have hρS : ∀ p, ρ p ∈ S := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp [ρ, f]
    | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      exact S.mul_mem hp (by simpa [ρ] using IntermediateField.subset_adjoin K (Set.range T) ⟨i, rfl⟩)
  have hφS : ∀ x, φ x ∈ S := by
    intro x
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial I κ) x
    rw [map_div₀, hφ, hφ]
    exact S.div_mem (hρS a) (hρS b)
  have hS : S ≤ φ.fieldRange.toIntermediateField (K := K) (fun k =>
      RingHom.mem_fieldRange.2 ⟨algebraMap _ _ (MvPolynomial.C (ψ.symm k)), by rw [hφ]; simp [ρ, f]⟩) := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact RingHom.mem_fieldRange.2 ⟨algebraMap _ _ (MvPolynomial.X i), by rw [hφ]; simp [ρ]⟩
  let g : FractionRing (MvPolynomial I κ) →+* S := φ.codRestrict S hφS
  have hg : Function.Bijective g := by
    refine ⟨fun x y h => φ.injective (congrArg Subtype.val h), ?_⟩
    rintro ⟨s, hs⟩
    obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.1 (hS hs)
    exact ⟨x, Subtype.ext hx⟩
  let _ := φ.toAlgebra
  exact Algebra.finrank_eq_of_equiv_equiv (RingEquiv.ofBijective g hg) (RingEquiv.refl L)
    (RingHom.ext fun x => rfl)
end ModelDimension
