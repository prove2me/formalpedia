-- Prove2me | Definitions.hex_da.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_CasimirOnParabolicInduction
-- name    : Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_CasimirOnParabolicInduction
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T02:58:16.26886+00:00
-- url     : https://prove2.me/theorems/da6d78ea-559c-5780-a37b-71176751a6a9
-- title:
--   Casimir On Parabolic Induction
-- statement:
--   Definitions and structural lemmas for Casimir On Parabolic Induction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/CasimirOnParabolicInduction.lean

import Definitions.hex_6e.hex_27.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_ExistsHasInfCharGL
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
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin GlobalTheory.BCWords
namespace PositivityTheory.Rg.Rs.PInfInd2A
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
end PositivityTheory.Rg.Rs.PInfInd2A
end


