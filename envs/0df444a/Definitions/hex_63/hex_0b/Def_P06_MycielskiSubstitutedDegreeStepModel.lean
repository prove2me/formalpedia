-- Prove2me | Definitions.hex_63.hex_0b.Def_P06_MycielskiSubstitutedDegreeStepModel
-- name    : P06_MycielskiSubstitutedDegreeStepModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T17:14:00.001289+00:00
-- url     : https://prove2.me/theorems/630bbda5-0d52-5e82-b67d-f4679d877d94
-- title:
--   Mycielski source composition after polynomial substitution
-- statement:
--   Imports the published source-parametric Mycielski composition and names the already-recolored coefficients obtained by evaluating the old coefficient polynomials under a chart-dependent polynomial substitution.
-- source:
--   Combines the published source-parametric Mycielski degree step with an independently proved ordinary polynomial substitution bound.

import Definitions.hex_4e.hex_eb.Def_P06_MycielskiSymbolicDegreeStepModel
import Mathlib.Algebra.MvPolynomial.Eval

set_option autoImplicit false
noncomputable section
namespace Mycielski.SymbolicSubstitution
open P06ActualMycielskiSlotStep Mycielski.SymbolicDegreeStep

def substitutedCoefficients {σ V E : Type} {q : Nat}
    (oldQ : Nat → Slot V E q → MvPolynomial σ (ZMod 2))
    (recoloring : Nat → σ → P) : Nat → Slot V E q → P :=
  fun a i => MvPolynomial.aeval (recoloring a) (oldQ a i)

end Mycielski.SymbolicSubstitution
end


