-- Prove2me | Definitions.hex_ad.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocMIterateDiag
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocMIterateDiag
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T15:58:53.466861+00:00
-- url     : https://prove2.me/theorems/adffaaf7-fd88-5c31-9aff-2247d07a861d
-- title:
--   Loc MIterate Diag
-- statement:
--   Definitions and structural lemmas for Loc MIterate Diag, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocMIterateDiag.lean

import Mathlib
import Definitions.hex_67.hex_08.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_FmTools
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC GlobalTheory.BCT PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F.RS
open PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.F.Tail
open PositivityTheory.Rg.BcB.F (LF)
namespace GlobalTheory.CompanionTheory.TailLocPow
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
variable {k : Type} [Fintype k]
end GlobalTheory.CompanionTheory.TailLocPow
end


