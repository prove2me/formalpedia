-- Prove2me | Definitions.hex_7e.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AcrisMemLatticeSub
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AcrisMemLatticeSub
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T15:14:39.788544+00:00
-- url     : https://prove2.me/theorems/7e179a64-1f86-5c8d-8e10-f5f0027e4f85
-- title:
--   Acris Mem Lattice Sub
-- statement:
--   Definitions and structural lemmas for Acris Mem Lattice Sub, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AcrisMemLatticeSub.lean

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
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
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
namespace GlobalTheory.CompanionTheory.LatCris
section Abstract
variable {W A B C : Type} [CommRing W] [CommRing A] [Algebra W A] [CommRing B] [Algebra ℚ B]
  [CommRing C] [Algebra ℚ C]
end Abstract
variable (l : ℕ) [Fact l.Prime]
local notation "𝔸" => Localization.Away (l : AInf ℂ_[l] l)
end GlobalTheory.CompanionTheory.LatCris


