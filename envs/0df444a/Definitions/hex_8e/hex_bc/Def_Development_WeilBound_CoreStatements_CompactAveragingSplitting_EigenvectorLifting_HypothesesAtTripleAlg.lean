-- Prove2me | Definitions.hex_8e.hex_bc.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_HypothesesAtTripleAlg
-- name    : Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_HypothesesAtTripleAlg
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T03:42:52.637649+00:00
-- url     : https://prove2.me/theorems/8ebc1f16-bb13-5f41-bba3-941a96d43616
-- title:
--   Hypotheses At Triple Alg
-- statement:
--   Definitions and structural lemmas for Hypotheses At Triple Alg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/HypothesesAtTripleAlg.lean

import Definitions.hex_52.hex_52.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_LocalDef
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThK.PT
open scoped Matrix
open GlobalTheory.WeilM
section Forms
variable {k : Type} [Field k] {K : Type} [CommRing K] [Algebra k K] {c : K →ₐ[k] K}
def anti (K : Type) [CommRing K] (n : ℕ) : Matrix (Fin n) (Fin n) K := fun i j => if i.val + j.val + 1 = n then 1 else 0
variable (c) in

def HasAnti {n : ℕ} (J : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ P Q : Matrix (Fin n) (Fin n) K, P * Q = 1 ∧ Q * P = 1 ∧ Pᵀ * J * P.map c = anti K n
end Forms
end PositivityTheory.ThK.PT


