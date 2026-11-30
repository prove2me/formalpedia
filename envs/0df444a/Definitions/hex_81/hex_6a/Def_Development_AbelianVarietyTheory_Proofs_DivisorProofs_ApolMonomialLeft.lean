-- Prove2me | Definitions.hex_81.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApolMonomialLeft
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApolMonomialLeft
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T10:11:33.456818+00:00
-- url     : https://prove2.me/theorems/816a1313-3d9f-4ef4-8989-bc9602b0c071
-- title:
--   Apol Monomial Left
-- statement:
--   Definitions and structural lemmas for Apol Monomial Left, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ApolMonomialLeft.lean

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
noncomputable section
namespace GlobalTheory.HodgeDegPos
section General
variable {S : Type} [Fintype S] [DecidableEq S]
def facM (m : S →₀ ℕ) : ℝ := ∏ s, ((m s).factorial : ℝ)
def apol (P : MvPolynomial S ℝ) : MvPolynomial S ℝ →ₗ[ℝ] ℝ :=
  (basisMonomials S ℝ).constr ℝ fun m => facM m * P.coeff m
def dirD (c : S → ℝ) : Derivation ℝ (MvPolynomial S ℝ) (MvPolynomial S ℝ) := ∑ s, c s • pderiv s
end General
section Deriv
variable {A : Type} [CommRing A] [Algebra ℝ A] (D : Derivation ℝ A A)
end Deriv
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
def rootP (p : ι × Fin N × Fin N) : Pol ι N := X (p.1, p.2.1) - X (p.1, p.2.2)
def cf (j : ℕ) (x : ι × Fin N) : ℝ := if (x.2 : ℕ) < j then -1 else 1
def crossP (ι : Type) [Fintype ι] (N j : ℕ) : Finset (ι × Fin N × Fin N) :=
  Finset.univ.filter fun p => (p.2.1 : ℕ) < j ∧ j ≤ (p.2.2 : ℕ)
def sameP (ι : Type) [Fintype ι] (N j : ℕ) : Finset (ι × Fin N × Fin N) :=
  Finset.univ.filter fun p => p.2.1 < p.2.2 ∧ ¬ ((p.2.1 : ℕ) < j ∧ j ≤ (p.2.2 : ℕ))
def fibExp (ι : Type) [Fintype ι] (N j : ℕ) (x : ι × Fin N) : ℕ :=
  if (x.2 : ℕ) < j then j - 1 - (x.2 : ℕ) else N - 1 - (x.2 : ℕ)
end GlobalTheory.HodgeDegPos


