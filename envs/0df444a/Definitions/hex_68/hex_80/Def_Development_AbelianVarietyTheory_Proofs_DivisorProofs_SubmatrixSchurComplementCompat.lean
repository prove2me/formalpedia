-- Prove2me | Definitions.hex_68.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubmatrixSchurComplementCompat
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubmatrixSchurComplementCompat
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T04:59:28.473606+00:00
-- url     : https://prove2.me/theorems/6880a40c-576b-55e4-8c49-d1fd08b7500e
-- title:
--   Submatrix Schur Complement Compat
-- statement:
--   Definitions and structural lemmas for Submatrix Schur Complement Compat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubmatrixSchurComplementCompat.lean

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
namespace GlobalTheory.HermFrame
open Matrix
section Summand
variable {m m' t l n : Type} [Fintype m] [Fintype m'] [Fintype t] [Fintype l]
  [DecidableEq m] [DecidableEq m'] [DecidableEq t] [DecidableEq l]
def summandMat (e : m' ⊕ t ≃ m) : Matrix m m' ℂ :=
  of fun p a => if p = e (Sum.inl a) then 1 else 0
variable {e : m' ⊕ t ≃ m} {K : Matrix (m ⊕ l) (m ⊕ l) ℂ} {K' : Matrix (m' ⊕ l) (m' ⊕ l) ℂ}
end Summand
section Forms
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V]
  {m m' t l : Type} [Fintype m] [Fintype m'] [Fintype t] [Fintype l]
  [DecidableEq m] [DecidableEq m'] [DecidableEq t] [DecidableEq l]
end Forms
end GlobalTheory.HermFrame


