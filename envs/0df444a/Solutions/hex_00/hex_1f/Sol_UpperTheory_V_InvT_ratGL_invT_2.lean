-- Prove2me | solution 2 for UpperTheory.V.InvT.ratGL_invT
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:35:15.839926+00:00
-- url     : https://prove2.me/submissions/3271c64c-0ec2-4229-a557-271fe491f246

import Mathlib
import Definitions.hex_99.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BlochKatoSelmerVanishes
import Definitions.hex_48.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOfBasis
import Definitions.hex_4e.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RInv2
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
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
theorem solution (γ : GL (Fin a) E) : ratGL E a (invT a E γ) = invT a (Ad E) (ratGL E a γ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
