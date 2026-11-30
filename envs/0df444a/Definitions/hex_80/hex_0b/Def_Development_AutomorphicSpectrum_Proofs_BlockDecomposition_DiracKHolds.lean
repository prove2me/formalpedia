-- Prove2me | Definitions.hex_80.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiracKHolds
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiracKHolds
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T18:46:52.440281+00:00
-- url     : https://prove2.me/theorems/800b112e-7f63-43fc-b55c-6dbdf2d7aafc
-- title:
--   Dirac KHolds
-- statement:
--   Definitions and structural lemmas for Dirac KHolds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DiracKHolds.lean

import Mathlib
import Definitions.hex_93.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairStructureOnLine
import Definitions.hex_da.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumMemOfStable
import Definitions.hex_7b.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CliffordHighestWeightVectorStatement
import Definitions.hex_16.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParthasarathyRaoVaradarajanStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.InjHw
namespace GlobalTheory.CompanionTheory.RealMult.DiracProof
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {σ : Matrix.unitaryGroup (Fin n) ℂ →* (V →ₗ[ℂ] V)} {Kf : Fin n → Fin n → Module.End ℂ V}
end GlobalTheory.CompanionTheory.RealMult.DiracProof
namespace GlobalTheory.CompanionTheory.RealMult
end GlobalTheory.CompanionTheory.RealMult


