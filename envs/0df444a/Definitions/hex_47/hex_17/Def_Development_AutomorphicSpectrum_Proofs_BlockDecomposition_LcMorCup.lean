-- Prove2me | Definitions.hex_47.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LcMorCup
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LcMorCup
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T10:43:27.694687+00:00
-- url     : https://prove2.me/theorems/4717cec1-c0fa-5c61-849f-044996a40b0f
-- title:
--   Lc Mor Cup
-- statement:
--   Definitions and structural lemmas for Lc Mor Cup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LcMorCup.lean

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
namespace GlobalTheory.CompanionTheory.EtCupF
variable {l : ℕ} [Fact l.Prime]
noncomputable def lcRing (hS : LcSpec) (H : RIn l) (A : PAlg l) (hA : A.IsTest) (n : ℕ) :
    LocallyConstant (SU A) (ZMod (l ^ n)) →+* A.Acr n where
  toFun := lcA A n
  map_one' := (hS l H A hA n).2.1
  map_mul' := (hS l H A hA n).2.2.1
  map_zero' := map_zero _
  map_add' := map_add _
variable {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
end GlobalTheory.CompanionTheory.EtCupF


