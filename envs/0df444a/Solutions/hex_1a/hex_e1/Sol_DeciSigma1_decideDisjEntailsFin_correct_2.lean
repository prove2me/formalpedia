-- Prove2me | solution 2 for DeciSigma1.decideDisjEntailsFin_correct
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:35:46.75259+00:00
-- url     : https://prove2.me/submissions/511e3753-1397-46e6-9391-89a28e9d260c

module
public import Definitions.hex_4f.hex_8a.Def_LeanPool_DeciSigma1_Encodings
public import Definitions.hex_44.hex_7c.Def_LeanPool_DeciSigma1_Holes_Fresh_ElementaryBound
public import Definitions.hex_42.hex_15.Def_LeanPool_DeciSigma1_Holes_Tail_ClosedForm
public import Mathlib.Tactic.Ring.RingNF
public import Definitions.hex_96.hex_0e.Def_LeanPool_DeciSigma1_Main
set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1
variable {n k : ℕ} {V : Type}
variable [Fintype V] [DecidableEq V]
theorem solution (c : Fin n → Bool) (Γ : List (Constraints.LitT n V))
    (q : Fin k → V × V) :
    @decide _ (decideDisjEntailsFin c Γ q) = true ↔ DisjEntailsFin c Γ q := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
