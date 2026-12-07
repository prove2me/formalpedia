-- Prove2me | solution 2 for GlobalTheory.TwistChoice.FamBuilt.twGood
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:21:01.326457+00:00
-- url     : https://prove2.me/submissions/77761240-9317-4f73-a6fc-ccf341175ef6

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_9f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeSame
import Definitions.hex_aa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiedChoiceOfReads
import Theorems.hex_77.hex_3f.Thm_GlobalTheory_TwistChoice_good_of_madeFrom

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
variable {D₀ D₁ : D7} {E₀ : IntegralHeckeForms.XD D₀} {E₁ : IntegralHeckeForms.XD D₁} {E : IntegralHeckeForms.XD D}
namespace GlobalTheory.TwistChoice
namespace FamBuilt
theorem _root_.solution {eps : ℝ} {Fm : FamP eps} (h : FamBuilt Fm) : TwGood Fm := by
  obtain ⟨x0, h⟩ := h
  refine ⟨x0, fun x hx0 hx i => ?_⟩
  obtain ⟨D₀, E₀, N₀, A, h1, h2⟩ := h x hx0 hx i
  exact good_of_madeFrom h1 h2 (Fm.ex x hx i).nch_tie (Fm.ties x i).baseField_isGalois
end FamBuilt
end GlobalTheory.TwistChoice
