-- Prove2me | Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T20:16:55.700833+00:00
-- url     : https://prove2.me/theorems/307f71ca-fdae-5853-8c72-8894d668c708
-- title:
--   Valuation Of Valuation Mod Square
-- statement:
--   Definitions and structural lemmas for Valuation Of Valuation Mod Square, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/AcrisKummerUnits/ValuationOfValuationModSquare.lean

import Mathlib
import Definitions.hex_c9.hex_6c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_TwistAcrisZeroPreservesFiltration
import Theorems.hex_2b.hex_a6.Thm_CrystallineSemistableComparison_RL_u_complete

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GroundTheory.PAdicHodge
namespace CrystallineSemistableComparison.R
variable {S : Type} [CommRing S]
end CrystallineSemistableComparison.R
namespace CrystallineSemistableComparison.PAlg
variable {l : ℕ} [Fact l.Prime] (A : PAlg l)
instance completeU : IsAdicComplete (Ideal.span {(l : A.U)}) A.U := RL.u_complete A
variable {A}
end CrystallineSemistableComparison.PAlg


