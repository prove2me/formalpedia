-- Prove2me | solution 1 for GlobalTheory.TwistChoice.twGood_of_made
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:43:38.919484+00:00
-- url     : https://prove2.me/submissions/8ec27593-d7f3-4fa6-aa0f-85cd70255782

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_9f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeSame
import Definitions.hex_aa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiedChoiceOfReads
import Theorems.hex_b2.hex_b5.Thm_GlobalTheory_TwistChoice_good_of_madeByExport
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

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
theorem solution {eps : ℝ} {Fm : FamP eps} (h : FamInputs Fm) (hm : FamMade Fm) : TwGood Fm := by
  obtain ⟨x0, h⟩ := h
  obtain ⟨x1, hm⟩ := hm
  refine ⟨max x0 x1, fun x hx0 hx i => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h x (le_of_max_le_left hx0) hx i
  obtain ⟨N0, hN, h5⟩ := hm x (le_of_max_le_right hx0) hx i
  obtain ⟨h6, S, h7⟩ := good_of_madeByExport (h1 N0 hN) h2 h3 h4 (Fm.ties x i).baseField_isGalois (Fm.ex x hx i).nch_tie h5
  exact ⟨h6, N0, S, h7⟩
