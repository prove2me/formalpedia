-- Prove2me | solution 1 for period_ring_base.BaseC.inv_uniq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:08:11.609371+00:00
-- url     : https://prove2.me/submissions/3f40e465-796a-4ac7-b896-1238c78e5665

import Definitions.hex_ef.hex_45.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_PeriodRingUnits_DieudonneManinBasisModification
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Definitions.hex_91.hex_1b.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InvRestrictScalarsMem
import Definitions.hex_33.hex_6a.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_AinfPlusInjectivity_ABInjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open period_ring_base
open Formalism.Per6 hiding σB aB
open GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst PfDRPst Matrix
open period_ring_base.BaseC
namespace period_ring_base.BaseC
theorem _root_.solution {R : Type*} [CommRing R] {a b c : R} (ha : a * c = 1) (hb : b * c = 1) : a = b :=
  calc a = a * (b * c) := by rw [hb, mul_one]
    _ = (a * c) * b := by ring
    _ = b := by rw [ha, one_mul]
end period_ring_base.BaseC
