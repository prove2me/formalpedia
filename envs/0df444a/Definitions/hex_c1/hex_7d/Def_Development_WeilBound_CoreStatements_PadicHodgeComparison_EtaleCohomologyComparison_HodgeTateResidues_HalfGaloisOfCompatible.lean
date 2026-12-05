-- Prove2me | Definitions.hex_c1.hex_7d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_HalfGaloisOfCompatible
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_HalfGaloisOfCompatible
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T22:52:21.51211+00:00
-- url     : https://prove2.me/theorems/c17dff59-f9f1-5a60-baf0-0b73024ba846
-- title:
--   Half Galois Of Compatible
-- statement:
--   Definitions and structural lemmas for Half Galois Of Compatible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/HalfGaloisOfCompatible.lean

import Mathlib
import Definitions.hex_71.hex_f5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ToYIsFirstChernIff
import Definitions.hex_df.hex_a2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_CompId
import Definitions.hex_a9.hex_1a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsLiftOneSOfLevEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers GroundTheory.PAdicHodge
namespace CrystallineSemistableComparison.HT
open PAlg H2
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} (ht : TFil l) (hs : CrisSurj l)
  {S : ∀ m, Lv (cb K ht hs) (m + 1)} (H : Hyp S)
def galY (M : Model l K) (σ : K.fixingSubgroup) (n : ℕ) : GlobalTheory.LogCris.Mor ((cb K ht hs).L M n) ((cb K ht hs).L M n)
    (galBase (IntermediateField.fixingSubgroupEquiv K σ) n) :=
  CrystallineSemistableComparison.SH.galM (B.schFn M.p) (okToOC l K) (IntermediateField.fixingSubgroupEquiv K σ) (galOC_okToOC _) false n
end CrystallineSemistableComparison.HT


