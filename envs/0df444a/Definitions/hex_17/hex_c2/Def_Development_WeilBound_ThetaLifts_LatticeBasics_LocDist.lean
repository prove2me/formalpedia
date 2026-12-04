-- Prove2me | Definitions.hex_17.hex_c2.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocDist
-- name    : Development_WeilBound_ThetaLifts_LatticeBasics_LocDist
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T17:07:51.051154+00:00
-- url     : https://prove2.me/theorems/17c26a20-0a61-561c-a419-c6d52cc96fd9
-- title:
--   Loc Dist
-- statement:
--   Definitions and structural lemmas for Loc Dist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/LocDist.lean

import Mathlib
import Definitions.hex_c2.hex_bf.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsStable
import Definitions.hex_7b.hex_ea.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocDistE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.ThK.Dbl
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] GlobalTheory.LocalData.complRel
end GlobalTheory.ThK.Dbl


