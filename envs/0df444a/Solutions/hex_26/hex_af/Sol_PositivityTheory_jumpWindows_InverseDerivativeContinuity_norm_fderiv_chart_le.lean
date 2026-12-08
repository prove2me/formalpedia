-- Prove2me | solution 1 for PositivityTheory.jumpWindows.InverseDerivativeContinuity.norm_fderiv_chart_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T03:59:11.654515+00:00
-- url     : https://prove2.me/submissions/d9273af9-d8d2-43b9-8bb1-97d7f68f03b5

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_bf.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspRapidDecaySiegelGL
import Definitions.hex_22.hex_b4.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_InverseDerivativeContinuity
import Theorems.hex_c9.hex_52.Thm_PositivityTheory_jumpWindows_InverseDerivativeContinuity_norm_mulL
import Theorems.hex_29.hex_21.Thm_PositivityTheory_jumpWindows_InverseDerivativeContinuity_chart_inv
import Theorems.hex_9e.hex_70.Thm_PositivityTheory_jumpWindows_InverseDerivativeContinuity_fderiv_chart
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter BoundedContinuousFunction
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.LFun Formalism.UG Formalism.L2.Host
open PositivityTheory PositivityTheory.jumpWindows PositivityTheory.jumpWindows.InverseDerivativeContinuity
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable [IsTotallyComplex E]
namespace PositivityTheory.jumpWindows.InverseDerivativeContinuity
theorem _root_.solution {f : GA E a → ℂ} (hf : f ∈ Sm E a) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ Z h, ‖lieD Z f h‖ ≤ K * ‖Z‖) (g : GA E a) {x : Lie E a} (hx : x ∈ invSet E a) :
    ‖fderiv ℝ (chart f g) x‖ ≤ K * (a * ‖invL x‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun Y => ?_
  obtain ⟨h, hh⟩ := chart_inv g hx
  rw [fderiv_chart hf g hx, hh]
  calc _ ≤ K * ‖(toL ((Matrix.of x)⁻¹ * Matrix.of Y) : Lie E a)‖ := hb _ _
    _ ≤ K * (a * ‖invL x‖ * ‖Y‖) := mul_le_mul_of_nonneg_left (norm_mulL (invL x) Y) hK
    _ = _ := by ring
end PositivityTheory.jumpWindows.InverseDerivativeContinuity
