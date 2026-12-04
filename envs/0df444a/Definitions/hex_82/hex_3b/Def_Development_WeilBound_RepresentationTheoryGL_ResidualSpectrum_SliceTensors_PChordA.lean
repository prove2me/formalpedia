-- Prove2me | Definitions.hex_82.hex_3b.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PChordA
-- name    : Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PChordA
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T16:43:15.34915+00:00
-- url     : https://prove2.me/theorems/823b1fe0-c402-5ac1-b4fc-31564009f33a
-- title:
--   PChord A
-- statement:
--   Definitions and structural lemmas for PChord A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PChordA.lean

import Definitions.hex_a7.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PExpTwA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin
namespace PositivityTheory.Rg.Rs.ChordArithmetic
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
end PositivityTheory.Rg.Rs.ChordArithmetic


