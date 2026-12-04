-- Prove2me | solution 1 for UpperTheory.V.InvT.invTL_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:15:35.033179+00:00
-- url     : https://prove2.me/submissions/3a3c5044-1def-4e05-b944-45b59d389213

import Mathlib
import Definitions.hex_99.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BlochKatoSelmerVanishes
import Definitions.hex_48.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOfBasis
import Definitions.hex_4e.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RInv2
import Theorems.hex_1c.hex_84.Thm_UpperTheory_V_InvT_invTL_val
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix MeasureTheory GlobalTheory.CuspRep
open UpperTheory UpperTheory.V UpperTheory.V.InvT
open scoped ContDiff
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A] {a : ℕ}
omit [NormedAlgebra ℝ A]
namespace UpperTheory.V.InvT
theorem _root_.solution : invTL (Matrix.of.symm (1 : Matrix (Fin a) (Fin a) A)) = Matrix.of.symm 1 :=
  (invTL_val 1).trans (by rw [map_one]; rfl)
end UpperTheory.V.InvT
