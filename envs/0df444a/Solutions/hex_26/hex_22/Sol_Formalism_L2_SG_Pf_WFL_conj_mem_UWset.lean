-- Prove2me | solution 1 for Formalism.L2.SG.Pf.WFL.conj_mem_UWset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:21:41.005057+00:00
-- url     : https://prove2.me/submissions/3818a3d8-de60-42fc-a540-6a8889439c08

import Mathlib
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Definitions.hex_70.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselFrame
import Theorems.hex_13.hex_5a.Thm_Formalism_L2_SG_Pf_WFL_colQ_eI
import Theorems.hex_45.hex_22.Thm_Formalism_L2_SG_Pf_WFL_colQ_esI
import Theorems.hex_55.hex_f0.Thm_Formalism_L2_SG_Pf_WFL_Qm_mulVec_bvec
import Theorems.hex_f5.hex_58.Thm_Formalism_L2_SG_Pf_WFL_Qi_mul_Qm
import Theorems.hex_ff.hex_e4.Thm_Formalism_L2_SG_Pf_WFL_conj_mem_UH
import Theorems.hex_8b.hex_ff.Thm_Formalism_L2_SG_Pf_WFL_Qi_e
import Theorems.hex_74.hex_ab.Thm_Formalism_L2_SG_Pf_WFL_Qi_f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.L2.SG.HidaSetting Formalism.QuantumDeterminants
open scoped InnerProductSpace
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WFL
variable {k r : ℕ}
variable {ε : Fin (2 * r + k + 1) → Bool} {e f : Fin r → Fin (2 * r + k + 1) → ℂ}
  {wf : Fin k → Fin (2 * r + k + 1) → ℂ} {z0 : Fin (2 * r + k + 1) → ℂ}
namespace Formalism.L2.SG.Pf.WFL
theorem _root_.solution (hF : IsFrameJ ε e f wf z0) {zB z : Fin (2 * r + k + 1) → ℂ}
    (hz : Qm e f wf z0 *ᵥ zB = z) {h : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (hU : hᴴ * Formalism.REAL.Jm ε * h = Formalism.REAL.Jm ε) (he : ∀ a, h *ᵥ e a = e a) (hf : ∀ a, h *ᵥ f a = f a)
    (hzz : h *ᵥ z = z) : Qi ε e f wf z0 * h * Qm e f wf z0 ∈ UWset k r zB := by
  refine ⟨conj_mem_UH hF hU, fun a => ⟨?_, ?_⟩, ?_⟩
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Qm_mulVec_bvec, colQ_eI, he, Qi_e hF]
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Qm_mulVec_bvec, colQ_esI, hf, Qi_f hF]
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hz, hzz, ← hz, Matrix.mulVec_mulVec, Qi_mul_Qm hF,
      Matrix.one_mulVec]
end Formalism.L2.SG.Pf.WFL
