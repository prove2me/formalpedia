-- Prove2me | Definitions.hex_fc.hex_3d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsMonicFactorOfRootSubsetProductEquation
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsMonicFactorOfRootSubsetProductEquation
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T12:24:34.302231+00:00
-- url     : https://prove2.me/theorems/fc3dc720-52fd-446f-a21c-df9967ba8f58
-- title:
--   Exists Monic Factor Of Root Subset Product Equation
-- statement:
--   Definitions and structural lemmas for Exists Monic Factor Of Root Subset Product Equation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsMonicFactorOfRootSubsetProductEquation.lean

import Mathlib
import Definitions.hex_93.hex_79.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsPolynomialEqMapEvalRootsOfPermInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
def Wt {A : Type} [CommRing A] (N m : ℕ) (α c' : A) (J : Finset (Fin N)) :
    MvPolynomial (Fin N) A :=
  MvPolynomial.C c' * ∏ J' ∈ (Finset.powersetCard m (Finset.univ : Finset (Fin N))).erase J,
    (MvPolynomial.C α - ∏ i ∈ J', MvPolynomial.X i)
def Ph {A : Type} [CommRing A] (N m : ℕ) (α c' : A)
    (f : Finset (Fin N) → Finset (Fin N)) : (MvPolynomial (Fin N) A)[X] :=
  ∑ J ∈ Finset.powersetCard m (Finset.univ : Finset (Fin N)),
    C (Wt N m α c' J) * ∏ i ∈ f J, (X - C (MvPolynomial.X i))
end


