-- Prove2me | Definitions.hex_3a.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsSelfDualLatticeIff
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsSelfDualLatticeIff
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:44:34.200744+00:00
-- url     : https://prove2.me/theorems/3aa45169-3f9a-562f-9bb5-87783b4f7d51
-- title:
--   Is Self Dual Lattice Iff
-- statement:
--   Definitions and structural lemmas for Is Self Dual Lattice Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsSelfDualLatticeIff.lean

import Mathlib
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_8d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FibOfZero
import Definitions.hex_a7.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualUnramifiedPlaces
import Definitions.hex_82.hex_f1.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_DualExponentDensity
import Definitions.hex_6e.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuadraticUnramifiedIffInertOrSplitStatement
import Definitions.hex_01.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFieldAdicCompletionTensorOfInertStatement
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotIsFieldAdicCompletionTensorOfSplitStatement
import Definitions.hex_ad.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdditiveCharConductorExistsStatement
import Definitions.hex_a8.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntegralClosureCompletedCMAlgebraCompactOpenStatement
import Definitions.hex_95.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormFiniteZerosOnLineCmExtStatement
import Definitions.hex_9e.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsCompactOpenUnitsSubgroupContinuousSqrtStatement
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AddHaarMapSmulOfNormEqOneStatement
import Definitions.hex_70.hex_da.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MeasureEqZeroOfFiniteInterLinesStatement
import Definitions.hex_74.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AveragedFibreMeasureComplFibreEqZeroStatement
import Definitions.hex_23.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HaarDisintegrationAveragedFibreMeasuresStatement
import Definitions.hex_82.hex_10.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntegrableContinuousOnAveragedFibreIntegralStatement
import Definitions.hex_f5.hex_83.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFibreFamilyUnivOfNullConeStatement
import Definitions.hex_9a.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContDensityOnEqFibreMassStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
noncomputable section
namespace GlobalTheory.LocalDensityCompare
section Top
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
@[reducible] def nontrivNormed : NontriviallyNormedField (Fv F v) :=
  { (inferInstance : NormedField (Fv F v)) with
    non_trivial := by
      obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
      have h1 := (NumberField.FinitePlace.norm_lt_one_iff_mem F v x).2 hx
      have h0 : NumberField.FinitePlace.embedding v (algebraMap (𝓞 F) F x) ≠ 0 := by
        rw [map_ne_zero]
        exact RingOfIntegers.coe_ne_zero_iff.2 hx0
      refine ⟨(NumberField.FinitePlace.embedding v (algebraMap (𝓞 F) F x))⁻¹, ?_⟩
      rw [norm_inv]
      exact (one_lt_inv₀ (norm_pos_iff.2 h0)).2 h1 }
variable (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
end Top
section Dict
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
variable {F E}
end Dict
end GlobalTheory.LocalDensityCompare


