-- Prove2me | solution 1 for GlobalTheory.SnMass.RootUniq.ptMat_cancel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:47:06.758981+00:00
-- url     : https://prove2.me/submissions/fef655ec-0902-4514-817d-76f2a180893d

import Mathlib
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_72.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootMeasureTransportDoubleCoset
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_76.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselRootMeasureIndependentOfChoices
import Theorems.hex_8e.hex_f8.Thm_GlobalTheory_SnMass_RootUniq_pt_perm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp.RootMove
open scoped ENNReal
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.RootUniq
namespace GlobalTheory.SnMass.RootUniq
theorem _root_.solution {m : ℕ} (p : Point ℂ m) {L L' : Matrix (Fin m) (Fin m) ℂ} (h : L * ptMat p = L' * ptMat p) :
    L = L' := by
  obtain ⟨σ, h1, -, h3, -, -, h6⟩ := pt_perm p
  ext a b
  have := congrFun (congrFun h a) (σ b)
  rw [h6, h6, h1] at this
  exact mul_right_cancel₀ (by have := h3 (σ b); rwa [h1] at this) this
end GlobalTheory.SnMass.RootUniq
