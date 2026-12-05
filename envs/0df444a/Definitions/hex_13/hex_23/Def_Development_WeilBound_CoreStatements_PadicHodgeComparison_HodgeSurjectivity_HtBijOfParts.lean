-- Prove2me | Definitions.hex_13.hex_23.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_HtBijOfParts
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_HtBijOfParts
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T22:53:22.095955+00:00
-- url     : https://prove2.me/theorems/1323b50c-37e5-5e00-a5d0-0cfdd937ad5e
-- title:
--   Ht Bij Of Parts
-- statement:
--   Definitions and structural lemmas for Ht Bij Of Parts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/HtBijOfParts.lean

import Definitions.hex_41.hex_d5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_OntoAllOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry
namespace CrystallineSemistableComparison.Onto
open HT
def HTBij : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) [FiniteDimensional ℚ_[l] K],
    ∃ P : HTPre l K, ∀ M : Model l K, M.Sm → (∀ n, P.Inj M n) ∧ (∀ d, M.Conn d → P.Top M d) ∧
      ∀ d, SmoothOfRelativeDimension d M.p → ∀ n, Surj P M n ∧
        Module.finrank ℚ_[l] (M.V n) = ∑ a ∈ Finset.range (n + 1), Module.finrank K (Hdg M.q a n)
end CrystallineSemistableComparison.Onto
end


