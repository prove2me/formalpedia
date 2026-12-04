-- Prove2me | Definitions.hex_01.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardCompactFrameEquiv
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardCompactFrameEquiv
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T10:54:00.864754+00:00
-- url     : https://prove2.me/theorems/01a3d9a4-0077-56f0-9fd5-a2d2f25bec69
-- title:
--   Standard Compact Frame Equiv
-- statement:
--   Definitions and structural lemmas for Standard Compact Frame Equiv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StandardCompactFrameEquiv.lean

import Definitions.hex_b0.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousFrameEquivSymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.RgEis GlobalTheory.CompanionTheory.SiegelFrame
noncomputable section
namespace GlobalTheory.CompanionTheory.SiegelFrame.StdCompact
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
end GlobalTheory.CompanionTheory.SiegelFrame.StdCompact


