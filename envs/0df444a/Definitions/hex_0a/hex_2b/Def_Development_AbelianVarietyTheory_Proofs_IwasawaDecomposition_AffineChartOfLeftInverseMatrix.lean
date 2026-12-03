-- Prove2me | Definitions.hex_0a.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AffineChartOfLeftInverseMatrix
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AffineChartOfLeftInverseMatrix
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T08:03:36.889459+00:00
-- url     : https://prove2.me/theorems/0a2b1354-97bc-5ba9-be73-5d3b36c9bfef
-- title:
--   Affine Chart Of Left Inverse Matrix
-- statement:
--   Definitions and structural lemmas for Affine Chart Of Left Inverse Matrix, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AffineChartOfLeftInverseMatrix.lean

import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Geo.Tor
open MvPolynomial GlobalTheory.ProjSpace
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
namespace GlobalTheory.SplitCells
variable {R : Type} [CommRing R] {N r : ℕ}
def lin (a : Fin (N + 1) → R) : MvPolynomial (Fin (N + 1)) R := ∑ j, C (a j) * X j
abbrev tv (R : Type) [CommRing R] (c : Fin (r + 1)) : Fin (r + 1) → MvPolynomial (Fin r) R :=
  Fin.insertNth (α := fun _ => MvPolynomial (Fin r) R) c 1 X
def res (Q : Matrix (Fin (N + 1)) (Fin (r + 1)) R) (Q' : Matrix (Fin (r + 1)) (Fin (N + 1)) R) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) R := 1 - Q * Q'
section
variable {Q : Matrix (Fin (N + 1)) (Fin (r + 1)) R} {Q' : Matrix (Fin (r + 1)) (Fin (N + 1)) R} (h : Q' * Q = 1)
include h
end
end GlobalTheory.SplitCells


