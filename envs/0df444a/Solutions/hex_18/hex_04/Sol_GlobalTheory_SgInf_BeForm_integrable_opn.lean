-- Prove2me | solution 1 for GlobalTheory.SgInf.BeForm.integrable_opn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:33:00.567678+00:00
-- url     : https://prove2.me/submissions/2bac68c8-672b-4876-9082-f0af32a05b7d

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_32.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupsClosedUnitaryWCompactStatement
import Definitions.hex_32.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselOpNormPowerIntegralLtTopClosedSubgroupStatement
import Definitions.hex_0d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelUnitaryGroupOpNormPropertiesStatement
import Definitions.hex_36.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselConstantBoundsOfGeTwoNPowFiveStatement
import Definitions.hex_74.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupRepTwistedIsUnitaryRepStatement
import Definitions.hex_3f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularBesselSubgroupsUWNStatement
import Definitions.hex_c5.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFormConvergesEquivariantHermitian
import Theorems.hex_02.hex_8b.Thm_GlobalTheory_SgInf_BeForm_continuous_of
import Theorems.hex_b7.hex_c8.Thm_GlobalTheory_T_besselModelUnitaryGroup_opNorm_properties


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace Topology
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.BeForm
variable {k r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {Wp : Type*} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp]
namespace GlobalTheory.SgInf.BeForm
theorem _root_.solution {μ : Measure (Mt k r)} {a : ℝ} (hint : normInt μ a < ⊤) :
    Integrable (fun x : Mt k r => opn (Matrix.of x : Mat k r) ^ (-a)) μ := by
  have hc : Continuous (fun x : Mt k r => opn (Matrix.of x : Mat k r)) :=
    (GlobalTheory.T.besselModelUnitaryGroup_opNorm_properties k r).2.2.1.comp GlobalTheory.SgInf.BeForm.continuous_of
  have hm : AEStronglyMeasurable (fun x : Mt k r => opn (Matrix.of x : Mat k r) ^ (-a)) μ :=
    (hc.measurable.pow_const (-a)).aestronglyMeasurable
  refine (lintegral_ofReal_ne_top_iff_integrable hm
    (Filter.Eventually.of_forall fun x => Real.rpow_nonneg ?_ _)).1 hint.ne
  exact norm_nonneg _
end GlobalTheory.SgInf.BeForm
