-- Prove2me | solution 1 for GlobalTheory.TraceDiagonal.tendsto_inner_of_dense
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:29:12.982496+00:00
-- url     : https://prove2.me/submissions/4562f903-6f14-4d5f-ad40-41484d97f17c

import Mathlib
import Definitions.hex_29.hex_e3.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TraceKernelDecomposition
import Definitions.hex_66.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SetIntegralNormRmulLe
import Definitions.hex_3e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegrableDescendOrbitSum
import Definitions.hex_52.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelLocallyFiniteContinuous
import Definitions.hex_58.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCompOfIsTraceClass
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ContinuousLinearMap Filter GlobalTheory.OpTrace GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.IndefiniteRowSideFullHecke.TraceKernelDecomposition
open scoped InnerProductSpace Topology ComplexConjugate
open GlobalTheory GlobalTheory.TraceDiagonal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
omit [CompleteSpace H]
namespace GlobalTheory.TraceDiagonal
theorem _root_.solution {P : ℕ → (H →L[ℂ] H)} (hP : ∀ m, ‖P m‖ ≤ 1) {S : Set H} (hS : Dense S)
    {q : H → H → ℂ} (hq : Continuous (Function.uncurry q))
    (h : ∀ b ∈ S, ∀ a ∈ S, Tendsto (fun m => ⟪b, P m a⟫_ℂ) atTop (𝓝 (q b a))) (b a : H) :
    Tendsto (fun m => ⟪b, P m a⟫_ℂ) atTop (𝓝 (q b a)) := by
  have hb : ∀ m (y : H), ‖P m y‖ ≤ ‖y‖ := fun m y =>
    ((P m).le_of_opNorm_le (hP m) y).trans_eq (one_mul _)
  have hlip1 : ∀ a' : H, UniformEquicontinuous (fun m (x : H) => ⟪x, P m a'⟫_ℂ) := by
    intro a'
    refine LipschitzWith.uniformEquicontinuous _ ‖a'‖₊ fun m => LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, ← inner_sub_left]
    calc ‖⟪x - y, P m a'⟫_ℂ‖ ≤ ‖x - y‖ * ‖P m a'‖ := norm_inner_le_norm _ _
      _ ≤ ‖x - y‖ * ‖a'‖ := by gcongr; exact hb m a'
      _ = ‖a'‖₊ * ‖x - y‖ := by rw [coe_nnnorm, mul_comm]
  have hlip2 : ∀ b' : H, UniformEquicontinuous (fun m (y : H) => ⟪b', P m y⟫_ℂ) := by
    intro b'
    refine LipschitzWith.uniformEquicontinuous _ ‖b'‖₊ fun m => LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, ← inner_sub_right, ← map_sub]
    calc ‖⟪b', P m (x - y)⟫_ℂ‖ ≤ ‖b'‖ * ‖P m (x - y)‖ := norm_inner_le_norm _ _
      _ ≤ ‖b'‖ * ‖x - y‖ := by gcongr; exact hb m _
      _ = ‖b'‖₊ * ‖x - y‖ := by rw [coe_nnnorm]
  have step1 : ∀ a' ∈ S, ∀ b' : H, Tendsto (fun m => ⟪b', P m a'⟫_ℂ) atTop (𝓝 (q b' a')) := by
    intro a' ha' b'
    have hf : Continuous fun x => q x a' := hq.comp (Continuous.prodMk_left a')
    have hcl := (hlip1 a').equicontinuous.isClosed_setOfPred_tendsto (l := atTop) hf
    exact hcl.closure_subset_iff.2 (fun x hx => h x hx a' ha') (hS b')
  have hf : Continuous fun y => q b y := hq.comp (Continuous.prodMk_right b)
  have hcl := (hlip2 b).equicontinuous.isClosed_setOfPred_tendsto (l := atTop) hf
  exact hcl.closure_subset_iff.2 (fun y hy => step1 y hy b) (hS a)
end GlobalTheory.TraceDiagonal
