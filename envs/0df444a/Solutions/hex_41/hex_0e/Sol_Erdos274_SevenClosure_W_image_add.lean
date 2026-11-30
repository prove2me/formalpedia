-- Prove2me | solution 1 for Erdos274.SevenClosure.W_image_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:24:53.17073+00:00
-- url     : https://prove2.me/submissions/f3e94bed-280b-499a-bd1c-714d4500d778

module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Group.Indicator
public import Definitions.hex_78.hex_e2.Def_Erdos274_KnownCases_Solvable_ExpWeight
public import Theorems.hex_6c.hex_4d.Thm_Erdos274_ExpWeight_W_image_add

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.SevenClosure
open Set ExpWeight
open scoped ENNReal
variable {ι κ : Type*} [Fintype ι] {r : ι → ℝ≥0∞}
namespace Erdos274.SevenClosure
theorem _root_.solution (s : Finset (ι → ℕ)) (e : ι → ℕ) :
    W r ((s.image (· + e) : Finset (ι → ℕ)) : Set (ι → ℕ)) =
      w r e * ∑ h ∈ s, w r h := ExpWeight.W_image_add s e
end Erdos274.SevenClosure
