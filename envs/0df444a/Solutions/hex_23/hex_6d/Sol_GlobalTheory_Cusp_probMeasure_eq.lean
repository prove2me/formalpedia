-- Prove2me | solution 1 for GlobalTheory.Cusp.probMeasure_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:06:13.179074+00:00
-- url     : https://prove2.me/submissions/9ff816d6-041c-4e32-a9b9-7cc3aea55312

import Mathlib
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_8b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IntegrableOnFundamentalDomainOfCocompact
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Theorems.hex_79.hex_d9.Thm_GlobalTheory_AutomorphicL2Unitary_quotMeasure_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal Pointwise
noncomputable section
open GlobalTheory GlobalTheory.Cusp
variable {G : Type} [Group G] [TopologicalSpace G] (Γ N : Subgroup G)
variable [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [DiscreteTopology Γ]
  [LocallyCompactSpace N]
variable {Γ N} {φ ψ : G → ℂ} {μ : Measure N} {𝓕 : Set N}
namespace GlobalTheory.Cusp
theorem _root_.solution (μ : Measure N) [μ.IsHaarMeasure] :
    probMeasure Γ N = (quotMeasure (Γ.subgroupOf N) μ univ)⁻¹ • quotMeasure (Γ.subgroupOf N) μ := by
  have h0 : ((Measure.haarScalarFactor μ Measure.haar : NNReal) : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.2 (Measure.haarScalarFactor_pos_of_isHaarMeasure μ Measure.haar).ne'
  conv_rhs => rw [Measure.isMulLeftInvariant_eq_smul μ Measure.haar]
  rw [ENNReal.smul_def, quotMeasure_smul, smul_smul, Measure.smul_apply, smul_eq_mul,
    ENNReal.mul_inv (Or.inl h0) (Or.inl ENNReal.coe_ne_top), mul_right_comm, ENNReal.inv_mul_cancel h0 ENNReal.coe_ne_top,
    one_mul, probMeasure]
end GlobalTheory.Cusp
