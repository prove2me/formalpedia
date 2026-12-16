-- Prove2me | solution 1 for GlobalTheory.RSPole.EulerPole.continuousOn_toReal_eulD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:28:14.510781+00:00
-- url     : https://prove2.me/submissions/34a0cd67-15d0-4111-a325-9f6708cc39d2

import Mathlib
import Definitions.hex_b7.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurDir
import Definitions.hex_e8.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MultisetProdMapProductEqProdProd
import Definitions.hex_55.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasProdLocalRankinSelbergFactorSelfOfEulerProduc
import Theorems.hex_7c.hex_6d.Thm_GlobalTheory_RSPole_EulerPole_schurDir_anti
import Theorems.hex_cb.hex_51.Thm_GlobalTheory_RSPole_EulerPole_continuousOn_toReal_schurDir
import Theorems.hex_bf.hex_ce.Thm_GlobalTheory_RSPole_EulerPole_one_le_toReal_schurDir
import Theorems.hex_95.hex_0e.Thm_GlobalTheory_RSPole_EulerPole_schurDir_ne_top
import Theorems.hex_fb.hex_d4.Thm_GlobalTheory_RSPole_EulerPole_summable_log
import Theorems.hex_c5.hex_ef.Thm_GlobalTheory_RSPole_EulerPole_toReal_eulD_eq_exp
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.JSW
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.RSPole GlobalTheory.RSPole.EulerPole
open Filter Topology GlobalTheory.RSPole Set
variable {I : Type} (q : I → ℕ) {n : ℕ} (a : I → Fin n → ℂ)
namespace GlobalTheory.RSPole.EulerPole
theorem _root_.solution (hq : ∀ w, 1 ≤ q w) (x₀ : ℝ) (hall : ∀ x, x₀ ≤ x → eulD q a x ≠ ⊤) :
    ContinuousOn (fun x => (eulD q a x).toReal) (Ici x₀) := by
  have hx₀ := hall x₀ le_rfl
  have hF : ∀ w x, x₀ ≤ x → 1 ≤ (schurDir (q w) (a w) x).toReal :=
    fun w x hx => one_le_toReal_schurDir _ _ _ (schurDir_ne_top q a x (hall x hx) w)
  have hc : ContinuousOn (fun x => ∑' w, Real.log (schurDir (q w) (a w) x).toReal) (Ici x₀) := by
    refine continuousOn_tsum (u := fun w => Real.log (schurDir (q w) (a w) x₀).toReal) (fun w => ?_)
      (summable_log q a x₀ hx₀) ?_
    · exact (continuousOn_toReal_schurDir (q w) (hq w) (a w) x₀ (schurDir_ne_top q a x₀ hx₀ w)).log
        fun x hx => (zero_lt_one.trans_le (hF w x hx)).ne'
    · intro w x hx
      rw [Real.norm_of_nonneg (Real.log_nonneg (hF w x hx))]
      refine Real.log_le_log (zero_lt_one.trans_le (hF w x hx)) ?_
      exact ENNReal.toReal_mono (schurDir_ne_top q a x₀ hx₀ w) (schurDir_anti (q w) (hq w) (a w) hx)
  exact (Real.continuous_exp.comp_continuousOn hc).congr fun x hx => toReal_eulD_eq_exp q a x (hall x hx)
end GlobalTheory.RSPole.EulerPole
