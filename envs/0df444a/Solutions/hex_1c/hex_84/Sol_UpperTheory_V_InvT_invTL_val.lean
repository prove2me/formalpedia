-- Prove2me | solution 1 for UpperTheory.V.InvT.invTL_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:59:54.565482+00:00
-- url     : https://prove2.me/submissions/30f663a5-e22d-42e8-9d4b-a7fd43ef1f86

import Mathlib
import Definitions.hex_99.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BlochKatoSelmerVanishes
import Definitions.hex_48.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOfBasis
import Definitions.hex_4e.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RInv2
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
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
theorem _root_.solution (y : GL (Fin a) A) : invTL (Matrix.of.symm y.val) = Matrix.of.symm (invT a A y).val :=
  congrArg (fun m : Matrix (Fin a) (Fin a) A => Matrix.of.symm mᵀ) (Matrix.coe_units_inv y).symm
end UpperTheory.V.InvT
