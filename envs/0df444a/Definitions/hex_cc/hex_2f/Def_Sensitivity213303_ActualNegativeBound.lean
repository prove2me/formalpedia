-- Prove2me | Definitions.hex_cc.hex_2f.Def_Sensitivity213303_ActualNegativeBound
-- name    : Sensitivity213303_ActualNegativeBound
-- status  : Definition
-- author  : @yousofy
-- created : 2026-10-25T22:26:48.225292+00:00
-- url     : https://prove2.me/theorems/cc2f55cd-3906-469b-a90d-ad19f3a972e9
-- title:
--   The numerical expression for negative-target repair costs
-- statement:
--   negativeExpr sums over all failure levels k up to the strong tolerance. Its k-th term is the record-derived bound negativeCount(caps,q,r,k) multiplied by the child A expression from the strong guard to the strong target threshold at k. This is the arithmetic counterpart of the actual tier-weighted negative-target repair bound.
-- source:
--   Original Lean formalization for the Prove2Me block-sensitivity-versus-sensitivity campaign, module ActualNegativeBound; source SHA256 4afbf5cf56d05f9b385717e11ba7ffcaccea8defccc630bd6537c882535bfb00.

import Definitions.hex_b0.hex_e0.Def_Sensitivity213303_ActualCapPrefix
import Definitions.hex_53.hex_99.Def_Sensitivity213303_ActualKindFilters
import Definitions.hex_a6.hex_72.Def_Sensitivity213303_ActualPrefixCaps
import Definitions.hex_b6.hex_22.Def_Sensitivity213303_ActualResidualCaps
import Definitions.hex_c4.hex_7f.Def_Sensitivity213303_ActualTargetAccounting
import Definitions.hex_23.hex_82.Def_Sensitivity213303_CandidateCoherence
import Definitions.hex_20.hex_f5.Def_Sensitivity213303_CapAlgorithm
import Definitions.hex_b9.hex_f4.Def_Sensitivity213303_ClosureHomogeneity
import Definitions.hex_e8.hex_62.Def_Sensitivity213303_FlatProfiles
import Definitions.hex_b0.hex_4f.Def_Sensitivity213303_FullProfileClosure
import Definitions.hex_61.hex_c3.Def_Sensitivity213303_GlobalAccounting
import Definitions.hex_bf.hex_3d.Def_Sensitivity213303_GradedCandidates
import Definitions.hex_39.hex_cb.Def_Sensitivity213303_GradedGlobalCover
import Definitions.hex_e3.hex_66.Def_Sensitivity213303_GradedPositiveBoundary
import Definitions.hex_3c.hex_3b.Def_Sensitivity213303_GuardAugmentation
import Definitions.hex_a7.hex_7b.Def_Sensitivity213303_HeadCostExpressions
import Definitions.hex_be.hex_67.Def_Sensitivity213303_HeadCosts
import Definitions.hex_20.hex_20.Def_Sensitivity213303_NumericAdmissibility
import Definitions.hex_02.hex_f0.Def_Sensitivity213303_NumericExpressions
import Definitions.hex_b0.hex_fa.Def_Sensitivity213303_ProfileClosures
import Definitions.hex_b2.hex_bb.Def_Sensitivity213303_Q2CandidateTypes
import Definitions.hex_bb.hex_45.Def_Sensitivity213303_Q2Enumeration
import Definitions.hex_cd.hex_48.Def_Sensitivity213303_Q2EnumerationBridge
import Definitions.hex_6e.hex_29.Def_Sensitivity213303_Q2RawExpressions
import Definitions.hex_f6.hex_b2.Def_Sensitivity213303_RecursiveLowerBounds
import Definitions.hex_d5.hex_36.Def_Sensitivity213303_ResidualCaps
import Definitions.hex_bd.hex_dd.Def_Sensitivity213303_TournamentHighRows
import Definitions.hex_db.hex_a2.Def_Sensitivity213303_WitnessLifting
import Definitions.hex_03.hex_e4.Def_SensitivityCampaign
import Definitions.hex_64.hex_1a.Def_SensitivitySeparation
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
namespace OAI.Paper320
end OAI.Paper320
namespace ThreeBoundActualTargets
end ThreeBoundActualTargets
namespace ThreeBoundFullProfile
end ThreeBoundFullProfile
namespace ThreeBoundGradedCandidates
end ThreeBoundGradedCandidates
namespace ThreeBoundGradedCover
end ThreeBoundGradedCover
namespace ThreeBoundHeadExpressions
end ThreeBoundHeadExpressions
namespace ThreeBoundNegativeGreedy
end ThreeBoundNegativeGreedy
namespace ThreeBoundNumeric
end ThreeBoundNumeric
namespace ThreeBoundNumericOrder
end ThreeBoundNumericOrder
namespace ThreeBoundProfiles
end ThreeBoundProfiles
namespace ThreeBoundWitness
end ThreeBoundWitness


set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

namespace ThreeBoundActualNegativeBound
open OAI.Paper320 ThreeBoundWitness ThreeBoundProfiles ThreeBoundGradedCandidates
open ThreeBoundGradedCover ThreeBoundActualTargets ThreeBoundNumeric ThreeBoundFullProfile
open ThreeBoundHeadExpressions ThreeBoundNumericOrder ThreeBoundNegativeGreedy
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {I V : Type} [Fintype I] [Fintype V]

def negativeExpr (n : ℕ) (caps : Caps) (c : Entry) (r : Q2Record) : Expr n :=
  Expr.sum ((List.range (c.tolerance+1)).map fun k =>
    negativeCount caps c.tolerance r k * aExpr n c.guard (c.threshold k))





end
end ThreeBoundActualNegativeBound


