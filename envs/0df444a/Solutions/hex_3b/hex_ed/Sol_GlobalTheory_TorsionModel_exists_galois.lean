-- Prove2me | solution 1 for GlobalTheory.TorsionModel.exists_galois
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:05:23.337584+00:00
-- url     : https://prove2.me/submissions/0d6a6c3f-d6c2-4358-9cd5-8ea5680c0cc1

import Mathlib
import Definitions.hex_d2.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPureBCId
import Definitions.hex_1f.hex_70.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FormalAlgebraisation_7c2ebf494af3a4ae
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCoeffCurveOver
import Definitions.hex_02.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsCmEllipticCurveIntegersWithPeriod
import Definitions.hex_c0.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EllPullExistsOAct
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HomExtDvrOfCardTorsion
import Definitions.hex_83.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionPointsUnconditional
import Definitions.hex_6e.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCmEllipticCurveGaloisTorsionSections

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PureLift
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.TorsionModel
theorem solution (B : Type) [CommRing B] [Module.Finite ℤ B] :
    ∃ (N : IntermediateField ℚ ℂ) (_ : NumberField N) (_ : IsGalois ℚ N), ∀ χ : B →+* ℂ,
      ∃ χ' : B →+* 𝓞 N, ((algebraMap N ℂ).comp (algebraMap (𝓞 N) N)).comp χ' = χ := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := B)
  have hi : ∀ b : B, IsIntegral ℤ b := fun b => IsIntegral.of_finite ℤ b
  choose p hp hp' using hi
  let q : Polynomial ℚ := (∏ b ∈ s, p b).map (algebraMap ℤ ℚ)
  have hq : q.Monic := (Polynomial.monic_prod_of_monic _ _ fun b _ => hp b).map _
  let N : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (q.rootSet ℂ)
  have hN : Polynomial.IsSplittingField ℚ N q :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : FiniteDimensional ℚ N := Polynomial.IsSplittingField.finiteDimensional N q
  have : Normal ℚ N := Normal.of_isSplittingField q
  have : NumberField N := ⟨⟩
  refine ⟨N, inferInstance, ⟨⟩, fun χ => ?_⟩
  have hm : ∀ b, χ b ∈ N := fun b => by
    have hb : b ∈ Submodule.span ℤ (s : Set B) := hs ▸ Submodule.mem_top
    induction hb using Submodule.span_induction with
    | mem c hc =>
      refine IntermediateField.subset_adjoin ℚ _ (Polynomial.mem_rootSet.2 ⟨hq.ne_zero, ?_⟩)
      rw [Polynomial.aeval_map_algebraMap, map_prod]
      refine Finset.prod_eq_zero hc ?_
      have h := congrArg χ (hp' c)
      rw [Polynomial.hom_eval₂, map_zero] at h
      rw [Polynomial.aeval_def, ← h]
      congr 1
      exact RingHom.ext_int _ _
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul r c _ hc => rw [map_zsmul]; exact zsmul_mem hc r
  let χ₁ : B →+* N := χ.codRestrict N hm
  exact ⟨χ₁.codRestrict (integralClosure ℤ N) fun b => (IsIntegral.of_finite ℤ b).map χ₁.toIntAlgHom, rfl⟩
