-- Prove2me | Definitions.hex_2f.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockDetParabolicFrame
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockDetParabolicFrame
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T11:08:35.391736+00:00
-- url     : https://prove2.me/theorems/2f3266f0-ed38-54b8-b429-fc82436fb31e
-- title:
--   Block Det Parabolic Frame
-- statement:
--   Definitions and structural lemmas for Block Det Parabolic Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BlockDetParabolicFrame.lean

import Mathlib
import Definitions.hex_b0.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousFrameEquivSymm
import Definitions.hex_42.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockDeterminantLaw
import Definitions.hex_5a.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviDecompOfBlockDet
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
namespace GlobalTheory.CompanionTheory.SiegelFrameDet
end GlobalTheory.CompanionTheory.SiegelFrameDet


