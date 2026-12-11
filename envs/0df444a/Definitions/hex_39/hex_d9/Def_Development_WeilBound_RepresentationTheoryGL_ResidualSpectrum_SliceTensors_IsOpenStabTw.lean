-- Prove2me | Definitions.hex_39.hex_d9.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_IsOpenStabTw
-- name    : Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_IsOpenStabTw
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T22:02:39.247526+00:00
-- url     : https://prove2.me/theorems/39d93165-4d28-5388-b999-b138cc9c046f
-- title:
--   Is Open Stab Tw
-- statement:
--   Definitions and structural lemmas for Is Open Stab Tw, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/IsOpenStabTw.lean

import Definitions.hex_3d.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSatCore
import Definitions.hex_f0.hex_d8.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSatTw
import Definitions.hex_50.hex_96.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_EventuallySatV
import Definitions.hex_6e.hex_27.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_ExistsHasInfCharGL
import Definitions.hex_71.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PProjA
import Definitions.hex_1a.hex_ed.Def_GroundTheory_PAdicHodge_AInfGalois
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin GlobalTheory.BCWords
namespace PositivityTheory.Rg.Rs
namespace SatakeInductionStabiliserOpen
open SatakeVectors PInfInd2A
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
def blkS (B₁ B₂ : Multiset ℂˣ) : Fin 2 → Multiset ℂˣ
  | ⟨0, _⟩ => B₁
  | ⟨1, _⟩ => B₂
end SatakeInductionStabiliserOpen
end PositivityTheory.Rg.Rs
end


