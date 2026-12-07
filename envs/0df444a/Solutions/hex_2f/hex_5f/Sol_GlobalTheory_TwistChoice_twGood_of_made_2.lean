-- Prove2me | solution 2 for GlobalTheory.TwistChoice.twGood_of_made
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:32:09.257916+00:00
-- url     : https://prove2.me/submissions/660b76c2-733d-4024-acd4-6ed71e476fe3

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_9f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeSame
import Definitions.hex_aa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiedChoiceOfReads
import Theorems.hex_b2.hex_b5.Thm_GlobalTheory_TwistChoice_good_of_madeByExport

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistChoice
variable {D : D7}
namespace GlobalTheory.TwistChoice
theorem _root_.solution {eps : ℝ} {Fm : FamP eps} (h : FamInputs Fm) (hm : FamMade Fm) : TwGood Fm := by
  obtain ⟨x0, h⟩ := h
  obtain ⟨x1, hm⟩ := hm
  refine ⟨max x0 x1, fun x hx0 hx i => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h x (le_of_max_le_left hx0) hx i
  obtain ⟨N0, hN, h5⟩ := hm x (le_of_max_le_right hx0) hx i
  obtain ⟨h6, S, h7⟩ := good_of_madeByExport (h1 N0 hN) h2 h3 h4 (Fm.ties x i).baseField_isGalois (Fm.ex x hx i).nch_tie h5
  exact ⟨h6, N0, S, h7⟩
end GlobalTheory.TwistChoice
