-- Prove2me | Definitions.hex_38.hex_cf.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PPrAut
-- name    : Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PPrAut
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T05:01:10.694785+00:00
-- url     : https://prove2.me/theorems/38cf1d41-747a-567c-8849-0aed19ba147a
-- title:
--   PPr Aut
-- statement:
--   Definitions and structural lemmas for PPr Aut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PPrAut.lean

import Definitions.hex_c4.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_TwistedSlicesSquareIntegrable
import Definitions.hex_b0.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportSum
import Definitions.hex_9d.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormDerivativeModerateGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspStab
namespace PositivityTheory.Rg.Rs.PrAut
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ}
end PositivityTheory.Rg.Rs.PrAut
end


