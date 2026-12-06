-- Prove2me | Definitions.hex_b0.hex_b8.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PIndMap
-- name    : Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PIndMap
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T20:58:13.140349+00:00
-- url     : https://prove2.me/theorems/b0b83bd0-222a-5274-8c0a-195bdcfc94c9
-- title:
--   PInd Map
-- statement:
--   Definitions and structural lemmas for PInd Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PIndMap.lean

import Definitions.hex_25.hex_e7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PIndMapF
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
open scoped ContDiff
namespace PositivityTheory.Rg.Rs
namespace InducedTensorMap.Main
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
end InducedTensorMap.Main
end PositivityTheory.Rg.Rs
end


