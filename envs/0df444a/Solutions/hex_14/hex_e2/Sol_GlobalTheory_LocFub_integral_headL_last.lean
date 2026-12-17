-- Prove2me | solution 1 for GlobalTheory.LocFub.integral_headL_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:40:59.908192+00:00
-- url     : https://prove2.me/submissions/5b848884-2a8f-4eb1-9779-f784df68a5da

import Mathlib
import Definitions.hex_a4.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeadLApply
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_3d.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeadLastMeasMeasurePreserving
import Theorems.hex_79.hex_d8.Thm_GlobalTheory_LocFub_headLastMeas_measurePreserving
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_93.hex_95.Thm_GlobalTheory_QBox_SV_prod
import Theorems.hex_ac.hex_b8.Thm_GlobalTheory_UT_PhiOrder_Rep_prod
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_a9.hex_54.Thm_ReciprocityTheory_PGsh_Up_MulStable_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.CxForm GlobalTheory.LocFub
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LocFub
namespace GlobalTheory.LocFub
theorem _root_.solution {n : ℕ} (F : V n → ℂ → ℝ)
    (hF : Integrable (fun v : V (n + 1) => F (headL n v) (v (Fin.last n)))) :
    Integrable (fun w => ∫ x, F w x) ∧ ∫ v, F (headL n v) (v (Fin.last n)) = ∫ w, ∫ x, F w x := by
  have hmp := headLastMeas_measurePreserving n
  have hc : (fun v : V (n + 1) => F (headL n v) (v (Fin.last n))) = Function.uncurry F ∘ headLastMeas n := rfl
  have hI : Integrable (Function.uncurry F) ((volume : Measure (V n)).prod (volume : Measure ℂ)) := by
    rw [hc] at hF
    exact (hmp.integrable_comp_emb (headLastMeas n).measurableEmbedding).1 hF
  refine ⟨hI.integral_prod_left, ?_⟩
  calc ∫ v, F (headL n v) (v (Fin.last n)) = ∫ v, Function.uncurry F (headLastMeas n v) := rfl
    _ = ∫ z, Function.uncurry F z ∂((volume : Measure (V n)).prod (volume : Measure ℂ)) :=
        hmp.integral_comp' (Function.uncurry F)
    _ = ∫ w, ∫ x, F w x := integral_prod _ hI
end GlobalTheory.LocFub
