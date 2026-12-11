-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSPlane.lintegral_shells
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:57:28.779597+00:00
-- url     : https://prove2.me/submissions/86f92204-a991-4fe8-bffc-6839b712f3cd

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_c3.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCompSymm
import Definitions.hex_5d.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergFifthOfSecond
import Theorems.hex_f8.hex_24.Thm_GlobalTheory_CompanionTheory_RSPlane_measurableSet_shell
import Theorems.hex_84.hex_14.Thm_GlobalTheory_CompanionTheory_RSPlane_iUnion_shell
import Theorems.hex_47.hex_2e.Thm_GlobalTheory_CompanionTheory_RSPlane_disjoint_shell
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_e2.hex_bd.Thm_PI_Residue_measurableSet_shell


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL)
open ValuativeRel
open scoped ValuativeRel ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSPlane
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.RSPlane
theorem _root_.solution (μ : Measure (Fin 2 → F)) (h0 : μ {0} = 0) (H : (Fin 2 → F) → ℝ≥0∞)
    (h : ℤ → ℝ≥0∞) (hH : ∀ n, ∀ r ∈ shell F n, H r = h n) :
    ∫⁻ r, H r ∂μ = ∑' n, h n * μ (shell F n) := by
  have hae : ∀ᵐ r ∂μ, r ∈ ⋃ n, shell F n := by
    rw [iUnion_shell]
    exact measure_eq_zero_iff_ae_notMem.mp h0
  rw [← Measure.restrict_eq_self_of_ae_mem hae, lintegral_iUnion measurableSet_shell disjoint_shell]
  refine tsum_congr fun n => ?_
  rw [Measure.restrict_eq_self_of_ae_mem hae,
    setLIntegral_congr_fun (measurableSet_shell n) (hH n), setLIntegral_const]
end GlobalTheory.CompanionTheory.RSPlane
