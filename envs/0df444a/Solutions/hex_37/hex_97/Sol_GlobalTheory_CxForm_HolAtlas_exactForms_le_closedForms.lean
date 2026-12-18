-- Prove2me | solution 1 for GlobalTheory.CxForm.HolAtlas.exactForms_le_closedForms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T22:51:54.164368+00:00
-- url     : https://prove2.me/submissions/68784f63-7cab-44e2-a623-869415593f30

import Mathlib
import Definitions.hex_eb.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DifferentiableAtDirD
import Definitions.hex_9a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjFsBasisOfUnitary
import Definitions.hex_75.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExactFormsLeClosedForms
import Theorems.hex_cd.hex_8f.Thm_GlobalTheory_CxForm_HolAtlas_dExt_dExt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.HolAtlas
variable {M M' M'' : Type} [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace M''] {n n' n'' : ℕ}
  (A : HolAtlas M n) (A' : HolAtlas M' n') (A'' : HolAtlas M'' n'')
variable {A}
namespace GlobalTheory.CxForm.HolAtlas
theorem _root_.solution (k : ℕ) : A.exactForms k ≤ A.closedForms k := by
  rintro _ ⟨h, η, hη, rfl⟩
  exact ⟨hη.dExt, h, dExt_dExt hη⟩
end GlobalTheory.CxForm.HolAtlas
