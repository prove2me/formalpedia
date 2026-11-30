-- Prove2me | Definitions.hex_b6.hex_22.Def_Sensitivity213303_ActualResidualCaps
-- name    : Sensitivity213303_ActualResidualCaps
-- status  : Definition
-- author  : @yousofy
-- created : 2026-10-25T22:24:49.958297+00:00
-- url     : https://prove2.me/theorems/b62278ca-761e-4b37-9b55-b9c3ce574373
-- title:
--   Sorted residual prefix sums of the actual high-head tournament
-- statement:
--   For every high head w, form its actual failed-guard count minus its outgoing degree within the high-head set. residualPrefix(m) sorts these natural residuals and sums the smallest m values. Selecting markers with these smallest residuals gives the numerical improvement in the source, double-dominator and marked target-prefix bounds.
-- source:
--   Original Lean formalization for the Prove2Me block-sensitivity-versus-sensitivity campaign, module ActualResidualCaps; source SHA256 51b59f64dad351405b415f3034ed5f5d52a9cd317d6020adfa4c1fc557a46782.

/- Residual marker bounds in the coordinates of the actual Boolean stage. -/
import Definitions.hex_a6.hex_72.Def_Sensitivity213303_ActualPrefixCaps
import Definitions.hex_c4.hex_7f.Def_Sensitivity213303_ActualTargetAccounting
import Definitions.hex_23.hex_82.Def_Sensitivity213303_CandidateCoherence
import Definitions.hex_61.hex_c3.Def_Sensitivity213303_GlobalAccounting
import Definitions.hex_bf.hex_3d.Def_Sensitivity213303_GradedCandidates
import Definitions.hex_39.hex_cb.Def_Sensitivity213303_GradedGlobalCover
import Definitions.hex_e3.hex_66.Def_Sensitivity213303_GradedPositiveBoundary
import Definitions.hex_3c.hex_3b.Def_Sensitivity213303_GuardAugmentation
import Definitions.hex_be.hex_67.Def_Sensitivity213303_HeadCosts
import Definitions.hex_b0.hex_fa.Def_Sensitivity213303_ProfileClosures
import Definitions.hex_b2.hex_bb.Def_Sensitivity213303_Q2CandidateTypes
import Definitions.hex_bb.hex_45.Def_Sensitivity213303_Q2Enumeration
import Definitions.hex_cd.hex_48.Def_Sensitivity213303_Q2EnumerationBridge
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
namespace OAI.Paper320
end OAI.Paper320
namespace ThreeBoundActualEnumeration
end ThreeBoundActualEnumeration
namespace ThreeBoundActualHeadCosts
end ThreeBoundActualHeadCosts
namespace ThreeBoundActualTargets
end ThreeBoundActualTargets
namespace ThreeBoundGradedCandidates
end ThreeBoundGradedCandidates
namespace ThreeBoundGradedCover
end ThreeBoundGradedCover
namespace ThreeBoundPrefixCaps
end ThreeBoundPrefixCaps
namespace ThreeBoundProfiles
end ThreeBoundProfiles
namespace ThreeBoundWitness
end ThreeBoundWitness


set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

namespace ThreeBoundActualResidualCaps
open OAI.Paper320 ThreeBoundWitness ThreeBoundProfiles ThreeBoundGradedCandidates
open ThreeBoundGradedCover ThreeBoundActualHeadCosts ThreeBoundActualEnumeration
open ThreeBoundActualTargets ThreeBoundPrefixCaps
open scoped Classical BigOperators
noncomputable section
variable {L I V : Type} [LinearOrder L] [Fintype I] [Fintype V]

def residualPrefix (S : Stage L I V) (F : L → (I → Bool) → Bool)
    (t : ℕ → L) (j : L) (x : ((V × Bool) × I) → Bool) (m : ℕ) : ℕ :=
  let H := highHeads S F t j x
  (((H.toList.map fun w => (failed S F j x w).card-(H.filter (S.Adj w)).card).mergeSort
    (· ≤ ·)).take m).sum







end
end ThreeBoundActualResidualCaps


