-- Prove2me | Definitions.hex_43.hex_df.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_IwasawaCompletion_ExistsUpperUnitaryComplex
-- name    : Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_IwasawaCompletion_ExistsUpperUnitaryComplex
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T20:51:56.711103+00:00
-- url     : https://prove2.me/theorems/43df3bee-1e79-5ac0-b08f-4c25e01ed1ef
-- title:
--   Exists Upper Unitary Complex
-- statement:
--   Definitions and structural lemmas for Exists Upper Unitary Complex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/IwasawaCompletion/ExistsUpperUnitaryComplex.lean

import Definitions.hex_67.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_IwasawaCompletion_FlDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.SmGL
open scoped ComplexOrder
namespace PositivityTheory.Rg.Rs.C3.Fl
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
end PositivityTheory.Rg.Rs.C3.Fl
end


