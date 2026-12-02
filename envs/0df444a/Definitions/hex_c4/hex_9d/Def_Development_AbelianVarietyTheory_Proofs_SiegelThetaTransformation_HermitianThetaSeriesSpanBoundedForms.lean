-- Prove2me | Definitions.hex_c4.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianThetaSeriesSpanBoundedForms
-- name    : Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianThetaSeriesSpanBoundedForms
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T12:22:14.273441+00:00
-- url     : https://prove2.me/theorems/c49d1dfc-5194-563b-8b0d-b6cc0e601d91
-- title:
--   Hermitian Theta Series Span Bounded Forms
-- statement:
--   Definitions and structural lemmas for Hermitian Theta Series Span Bounded Forms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/HermitianThetaSeriesSpanBoundedForms.lean

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_0a.hex_03.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_GaussianKernelIntegrableOnThinSlab
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SetIntegralCompOfStable
import Definitions.hex_b4.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MeasurePreservingMulLeft
import Definitions.hex_2c.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PeriodsLactSymplectic
import Definitions.hex_05.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FiniteClsAndStab
import Definitions.hex_94.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsFamilyInvariantOfFockInner
import Definitions.hex_83.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LatticeOperatorCoefficients
import Definitions.hex_e1.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsFundamentalDomain
import Definitions.hex_3a.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_KernelIdentity
import Definitions.hex_13.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SummableSetIntegralOfSummableNorm
import Definitions.hex_e9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IsOpenFrames
import Definitions.hex_ef.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IntegrableTsumOfSummableIntegralNorm
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
namespace GlobalTheory.SW.SpanMain
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
@[reducible] noncomputable def frameAct (Δ : Subgroup (GL (Fin r) E)) :
    MulAction Δ (Frame X.Ψ r) where
  smul γ x := lact γ x
  one_smul x := by
    funext τ
    change (1 : Matrix (Fin r) (Fin r) E).map τ.1 * mat x τ = mat x τ
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
  mul_smul γ' γ x := by
    funext τ
    change (((γ' : GL (Fin r) E) : Matrix (Fin r) (Fin r) E) *
      ((γ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E)).map τ.1 * mat x τ =
      ((γ' : GL (Fin r) E) : Matrix (Fin r) (Fin r) E).map τ.1 *
        (((γ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E).map τ.1 * mat x τ)
    rw [Matrix.map_mul, Matrix.mul_assoc]
end GlobalTheory.SW.SpanMain


