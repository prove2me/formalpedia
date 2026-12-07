-- Prove2me | solution 2 for QEC.Semantics.Qudit.finrank_quditRegister_eq_prod_dimensions
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:34:23.866889+00:00
-- url     : https://prove2.me/submissions/45026799-9361-425e-8046-a27463b4c3af

import Definitions.hex_55.hex_cb.Def_QEC_Semantics_Entropy_FiniteDimensional
import Definitions.hex_99.hex_6c.Def_QEC_Semantics_ErrorCorrection_QuditSubsystem
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Definitions.hex_fc.hex_b2.Def_QEC_Semantics_Entropy_QuditBounds
set_option autoImplicit false
universe u
open QEC
open QEC.Semantics
open scoped BigOperators ComplexOrder
noncomputable section
open QEC.Semantics.Qudit
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
theorem solution (q : ι -> Nat) :
    Module.finrank Complex (QuditRegister q) = ∏ i, q i := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
