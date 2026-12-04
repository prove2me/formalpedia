-- Prove2me | Definitions.hex_92.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelGaloisIsDPMorphism
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelGaloisIsDPMorphism
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T15:14:44.683953+00:00
-- url     : https://prove2.me/theorems/92ff1787-6e42-5b3b-be24-7e939d533d7f
-- title:
--   Level Galois Is DPMorphism
-- statement:
--   Definitions and structural lemmas for Level Galois Is DPMorphism, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelGaloisIsDPMorphism.lean

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_df.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistFrobeniusFiltrationCompat
import Definitions.hex_c1.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeIsDPMorphismOfCompat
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
namespace GlobalTheory.CompanionTheory.LatSigDP
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {M : ℕ}
end GlobalTheory.CompanionTheory.LatSigDP


