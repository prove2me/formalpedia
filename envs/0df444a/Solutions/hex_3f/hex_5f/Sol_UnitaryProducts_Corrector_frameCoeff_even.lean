-- Prove2me | solution 1 for UnitaryProducts.Corrector.frameCoeff_even
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:03:03.907824+00:00
-- url     : https://prove2.me/submissions/553c4699-5d05-4e53-aec9-30c9473ef19c

module
public import Mathlib
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions

set_option autoImplicit true
@[expose] public section
public section
open Real
open scoped BigOperators
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector
namespace UnitaryProducts.Corrector
theorem _root_.solution (k : ℕ) : frameCoeff (2 * k) = frameEvenCoeff k := by
  simp [frameCoeff]
end UnitaryProducts.Corrector
