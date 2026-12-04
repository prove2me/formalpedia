-- Prove2me | Definitions.hex_07.hex_52.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PAscAll
-- name    : Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PAscAll
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T16:45:14.05368+00:00
-- url     : https://prove2.me/theorems/0752a568-d2b8-5809-a989-c2df9894a8e4
-- title:
--   PAsc All
-- statement:
--   Definitions and structural lemmas for PAsc All, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PAscAll.lean

import Definitions.hex_c4.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_TwistedSlicesSquareIntegrable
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
namespace PositivityTheory.Rg.Rs
namespace PAscAll
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
end PAscAll
end PositivityTheory.Rg.Rs
end


