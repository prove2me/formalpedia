-- Prove2me | solution 1 for GlobalTheory.ZJ.exists_reduced_fibre_localRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:44:36.005529+00:00
-- url     : https://prove2.me/submissions/50453d4e-59da-4e8a-baef-55f931be981a

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_e9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KbIsAlgClosedAndConj
import Definitions.hex_85.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AlgHomEqOfReductionEqOfCoordsEq
import Definitions.hex_e2.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClassicalPointEqOfReductionCoords
import Theorems.hex_d9.hex_02.Thm_GlobalTheory_Points_PtsOver_map_map
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_0f.hex_c9.Thm_GlobalTheory_isReduced_algebra_of_smooth_of_isReduced
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
noncomputable section
open GlobalTheory GlobalTheory.ZJ
namespace GlobalTheory.ZJ
theorem _root_.solution {O B : Type} [CommRing O] [IsLocalRing O] [CommRing B] [Algebra O B]
    [Algebra.Smooth O B] (s : B →ₐ[O] O) :
    ∃ (L : Type) (_ : CommRing L) (_ : IsLocalRing L) (_ : _root_.IsReduced L) (π : B →+* L)
      (κ : IsLocalRing.ResidueField O →+* L) (ε : L →+* IsLocalRing.ResidueField O),
      π.comp (algebraMap O B) = κ.comp (IsLocalRing.residue O) ∧
      ε.comp π = (IsLocalRing.residue O).comp s ∧ (∀ x, ε (κ x) = x) ∧ (∀ x, ε x ≠ 0 → IsUnit x) ∧
      ∀ (I : Ideal B) (b : B), π b ∈ I.map π → ∃ t : B, IsUnit (s t) ∧
        t * b ∈ I ⊔ (IsLocalRing.maximalIdeal O).map (algebraMap O B) := by
  let M : Ideal B := (IsLocalRing.maximalIdeal O).map (algebraMap O B)
  let D := B ⧸ M
  have hD : _root_.IsReduced D := by
    have : _root_.IsReduced (TensorProduct O (IsLocalRing.ResidueField O) B) :=
      GlobalTheory.isReduced_algebra_of_smooth_of_isReduced (IsLocalRing.ResidueField O) _
    have e := Algebra.TensorProduct.quotIdealMapEquivTensorQuot B (IsLocalRing.maximalIdeal O)
    have e' := Algebra.TensorProduct.comm O B (IsLocalRing.ResidueField O)
    exact isReduced_of_injective (e.toRingEquiv.trans e'.toRingEquiv) (RingEquiv.injective _)
  let ε₀ : D →+* IsLocalRing.ResidueField O :=
    Ideal.Quotient.lift M ((IsLocalRing.residue O).comp s) (by
      intro b hb
      have : M ≤ RingHom.ker ((IsLocalRing.residue O).comp (s : B →+* O)) := by
        rw [Ideal.map_le_iff_le_comap]
        intro x hx
        simpa [RingHom.mem_ker, IsLocalRing.residue_eq_zero_iff] using hx
      exact this hb)
  let q : Ideal D := RingHom.ker ε₀
  have hq : q.IsPrime := RingHom.ker_isPrime _
  let L := Localization.AtPrime q
  have hε : ∀ y : q.primeCompl, IsUnit (ε₀ y) := fun y => Ne.isUnit y.2
  let ε : L →+* IsLocalRing.ResidueField O := IsLocalization.lift hε
  let κ₀ : IsLocalRing.ResidueField O →+* D :=
    Ideal.quotientMap M (algebraMap O B) Ideal.le_comap_map
  refine ⟨L, inferInstance, inferInstance, inferInstance, (algebraMap D L).comp (Ideal.Quotient.mk M),
    (algebraMap D L).comp κ₀, ε, rfl, ?_, ?_, ?_, ?_⟩
  · ext b
    simp only [ε, RingHom.comp_apply, IsLocalization.lift_eq]
    rfl
  · intro x
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
    have : κ₀ (IsLocalRing.residue O x) = Ideal.Quotient.mk M (algebraMap O B x) := rfl
    simp only [ε, RingHom.comp_apply, IsLocalization.lift_eq, this]
    exact congrArg (IsLocalRing.residue O) (s.commutes x)
  · intro x hx
    obtain ⟨⟨d, t⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl x
    rw [IsLocalization.AtPrime.isUnit_mk'_iff L q]
    intro hd
    apply hx
    simp only [ε]
    rw [IsLocalization.lift_mk'_spec]
    rw [mul_zero]
    exact hd
  · intro I b hb
    rw [← Ideal.map_map, RingHom.comp_apply,
      IsLocalization.algebraMap_mem_map_algebraMap_iff q.primeCompl] at hb
    obtain ⟨t, ht, hb⟩ := hb
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
    refine ⟨t, ?_, ?_⟩
    · rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
      exact ht
    · rw [← map_mul, ← Ideal.mem_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective] at hb
      simpa [← RingHom.ker_eq_comap_bot] using hb
end GlobalTheory.ZJ
