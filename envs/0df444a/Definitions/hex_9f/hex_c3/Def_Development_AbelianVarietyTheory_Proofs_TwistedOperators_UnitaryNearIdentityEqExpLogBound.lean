-- Prove2me | Definitions.hex_9f.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryNearIdentityEqExpLogBound
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryNearIdentityEqExpLogBound
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T04:52:28.323056+00:00
-- url     : https://prove2.me/theorems/9fc3e2a5-ddb8-49c8-8082-b7f349061462
-- title:
--   Unitary Near Identity Eq Exp Log Bound
-- statement:
--   Definitions and structural lemmas for Unitary Near Identity Eq Exp Log Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryNearIdentityEqExpLogBound.lean

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.MatLog
open NormedSpace
def lc (k : ℕ) : ℂ := (-1) ^ k / (k + 1)
section Gen
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
def logS (y : A) : A := ∑' k : ℕ, lc k • y ^ (k + 1)
end Gen
end GlobalTheory.MatLog
namespace GlobalTheory.MatLog
open NormedSpace
section Comm
variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
end Comm
end GlobalTheory.MatLog
namespace GlobalTheory.MatLog
open NormedSpace
end GlobalTheory.MatLog
namespace GlobalTheory.MatLog
open NormedSpace
end GlobalTheory.MatLog
noncomputable section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory.SepReal
namespace GlobalTheory.SepReal.LogNearPf
open NormedSpace GlobalTheory.MatLog
section Frob
open scoped Matrix.Norms.Frobenius
end Frob
end GlobalTheory.SepReal.LogNearPf
namespace GlobalTheory.SepReal
open NormedSpace GlobalTheory.MatLog GlobalTheory.SepReal.LogNearPf
section Main
open scoped Matrix.Norms.Frobenius
end Main
end GlobalTheory.SepReal


