-- Prove2me | Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T12:54:39.411673+00:00
-- url     : https://prove2.me/theorems/eeec1075-9c09-5051-afc8-869b08eaf19a
-- title:
--   Flag Degree Eq Form Degree
-- statement:
--   Definitions and structural lemmas for Flag Degree Eq Form Degree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagDegreeEqFormDegree.lean

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm Formalism.DegreeFormula
namespace GlobalTheory.FlagFormDeg
section General
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
def apolar (P : MvPolynomial V ℝ) : MvPolynomial V ℝ →ₗ[ℝ] ℝ :=
  (basisMonomials V ℝ).constr ℝ fun m => (∏ x, ((m x).factorial : ℝ)) * P.coeff m
end General
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
def inc (e : ι × Fin N × Fin N) (x : ι × Fin N) : ℝ :=
  if e.2.1 < e.2.2 then (if x = (e.1, e.2.2) then 1 else 0) - (if x = (e.1, e.2.1) then 1 else 0) else 0
def pairs (ι : Type) [Fintype ι] (N : ℕ) : Finset (ι × Fin N × Fin N) := Finset.univ.filter fun e => e.2.1 < e.2.2
end GlobalTheory.FlagFormDeg


