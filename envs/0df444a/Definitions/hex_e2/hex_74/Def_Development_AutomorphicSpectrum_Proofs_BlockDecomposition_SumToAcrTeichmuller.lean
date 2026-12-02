-- Prove2me | Definitions.hex_e2.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumToAcrTeichmuller
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumToAcrTeichmuller
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T10:43:23.315168+00:00
-- url     : https://prove2.me/theorems/e274d5a2-6194-5537-a2f9-560ef288fe69
-- title:
--   Sum To Acr Teichmuller
-- statement:
--   Definitions and structural lemmas for Sum To Acr Teichmuller, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SumToAcrTeichmuller.lean

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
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
noncomputable section
namespace GlobalTheory.CompanionTheory.LcNatProof
variable {l : ℕ} [Fact l.Prime]
end GlobalTheory.CompanionTheory.LcNatProof


