-- Prove2me | Definitions.hex_7a.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PlacesOffFirstOrbits
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_PlacesOffFirstOrbits
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:24:36.010619+00:00
-- url     : https://prove2.me/theorems/7a2ba153-2414-5f47-a20d-6892e611e813
-- title:
--   Places Off First Orbits
-- statement:
--   Definitions and structural lemmas for Places Off First Orbits, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PlacesOffFirstOrbits.lean

import Mathlib
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_9a.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsPlaceCofactorValuationLowerBound
import Definitions.hex_d1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrimeOfLiesOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.FrobeniusOrbits GlobalTheory.TwU Classical
namespace GlobalTheory.SecondOrbits
section Abstract
variable {V H : Type} [AddCommGroup H] [Finite H] {h : H} {bs : H → H}
end Abstract
open NumberField GlobalTheory.InertCompare
end GlobalTheory.SecondOrbits


