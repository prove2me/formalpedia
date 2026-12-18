-- Prove2me | solution 1 for GlobalTheory.CxForm.HolAtlas.HSm.mulClosed_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T23:00:41.130715+00:00
-- url     : https://prove2.me/submissions/a33f6168-6e25-4dcd-859a-d294b16aff98

import Mathlib
import Definitions.hex_eb.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DifferentiableAtDirD
import Definitions.hex_9a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjFsBasisOfUnitary
import Definitions.hex_75.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExactFormsLeClosedForms
import Theorems.hex_9f.hex_59.Thm_GlobalTheory_CxForm_HolAtlas_IsDeg_mul_comm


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
open GlobalTheory.CxForm.HolAtlas.HSm
namespace GlobalTheory.CxForm.HolAtlas.HSm
theorem _root_.solution {k l : ℕ} (α : A.closedForms k) (β : A.closedForms l) :
    (mulClosed A k l α β : A.Fld) = (-1 : ℂ) ^ (k * l) • (mulClosed A l k β α : A.Fld) :=
  α.2.2.1.mul_comm β.2.2.1
end GlobalTheory.CxForm.HolAtlas.HSm
