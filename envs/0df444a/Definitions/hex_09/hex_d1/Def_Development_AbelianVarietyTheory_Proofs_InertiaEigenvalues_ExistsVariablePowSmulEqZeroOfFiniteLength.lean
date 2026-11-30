-- Prove2me | Definitions.hex_09.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsVariablePowSmulEqZeroOfFiniteLength
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsVariablePowSmulEqZeroOfFiniteLength
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T13:04:40.467799+00:00
-- url     : https://prove2.me/theorems/09d17458-71d2-4671-9fc9-c144a43c077a
-- title:
--   Exists Variable Pow Smul Eq Zero Of Finite Length
-- statement:
--   Definitions and structural lemmas for Exists Variable Pow Smul Eq Zero Of Finite Length, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsVariablePowSmulEqZeroOfFiniteLength.lean

import Mathlib
import Definitions.hex_06.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapMemA
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK Matrix GlobalTheory.LiftCoker
namespace GlobalTheory.UPow
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
end GlobalTheory.UPow


