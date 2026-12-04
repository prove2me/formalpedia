-- Prove2me | Definitions.hex_ba.hex_af.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_IwasawaCompletion_RestrictAtPointHolds
-- name    : Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_IwasawaCompletion_RestrictAtPointHolds
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T22:55:26.519125+00:00
-- url     : https://prove2.me/theorems/baaf5f31-8378-59b9-9b50-1c5b97c8bdc2
-- title:
--   Restrict At Point Holds
-- statement:
--   Definitions and structural lemmas for Restrict At Point Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/IwasawaCompletion/RestrictAtPointHolds.lean

import Definitions.hex_b8.hex_2a.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_LsProps
import Definitions.hex_2e.hex_7a.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_IwasawaCompletion_ExistsIwasawaLeft
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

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
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.Rg.Rs.C3.Rap
open PositivityTheory.RSHS.LS PositivityTheory.Rg.Rs.C3.Fl
end PositivityTheory.Rg.Rs.C3.Rap
end


