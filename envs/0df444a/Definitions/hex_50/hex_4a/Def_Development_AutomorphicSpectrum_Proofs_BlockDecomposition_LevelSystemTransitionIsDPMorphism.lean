-- Prove2me | Definitions.hex_50.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelSystemTransitionIsDPMorphism
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelSystemTransitionIsDPMorphism
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T15:15:36.029809+00:00
-- url     : https://prove2.me/theorems/504aa5ec-f8ef-5f4e-ad65-c13377843a68
-- title:
--   Level System Transition Is DPMorphism
-- statement:
--   Definitions and structural lemmas for Level System Transition Is DPMorphism, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelSystemTransitionIsDPMorphism.lean

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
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
noncomputable section
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
namespace GlobalTheory.CompanionTheory.LatC
section Gen
variable {W B W' B' : Type} [CommRing W] [CommRing B] [Algebra ℚ B] [CommRing W'] [CommRing B'] [Algebra ℚ B']
  (f : W →+* B) (ξ : W) (f' : W' →+* B') (ξ' : W') (l M : ℕ)
end Gen
variable {l : ℕ} [Fact l.Prime]
end GlobalTheory.CompanionTheory.LatC


