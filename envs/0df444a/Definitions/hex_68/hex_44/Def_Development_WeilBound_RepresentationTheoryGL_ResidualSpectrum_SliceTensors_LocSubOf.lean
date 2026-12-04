-- Prove2me | Definitions.hex_68.hex_44.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_LocSubOf
-- name    : Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_LocSubOf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T22:55:45.903661+00:00
-- url     : https://prove2.me/theorems/6844065e-f241-5333-84e9-9fafe71aa979
-- title:
--   Loc Sub Of
-- statement:
--   Definitions and structural lemmas for Loc Sub Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/LocSubOf.lean

import Definitions.hex_b8.hex_2a.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_LsProps
import Definitions.hex_87.hex_7b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_ResidualSpectrumHilbertSum_ResidualSpectrumTensors_PiTensorTwistTprod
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
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.PRep GlobalTheory.LocGL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.Rg.Rs.LsTop
open PositivityTheory.RSHS.LS
end PositivityTheory.Rg.Rs.LsTop
end


