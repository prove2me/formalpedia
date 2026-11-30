-- Prove2me | Definitions.hex_46.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalAtMulTriangularIntVec
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalAtMulTriangularIntVec
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T23:17:56.646457+00:00
-- url     : https://prove2.me/theorems/462d86a7-b137-52d0-940b-48a4496ba187
-- title:
--   Eval At Mul Triangular Int Vec
-- statement:
--   Definitions and structural lemmas for Eval At Mul Triangular Int Vec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvalAtMulTriangularIntVec.lean

import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_07.hex_07.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementG
import Definitions.hex_be.hex_bc.Def_Formalism_PolynomialDimension_WeylDim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.DefPt MvPolynomial
open scoped Matrix
noncomputable section
namespace GlobalTheory.DefPt
def genUpperTri (n : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℤ) :=
  Matrix.of fun i j => if i ≤ j then X (i, j) else 0
end GlobalTheory.DefPt
end


