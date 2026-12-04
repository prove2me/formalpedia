-- Prove2me | solution 1 for GlobalTheory.ExpAtTypePrimes.perGe_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:26:12.725086+00:00
-- url     : https://prove2.me/submissions/fb951664-f246-478b-9ef9-4a0b67bc1ada

import Mathlib
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_3f.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_PeriodLowerBounds
import Definitions.hex_10.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ColumnAvoidanceConditions
import Definitions.hex_4d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PeriodBoundIff
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExpAtTypePrimes
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G NumberField IsDedekindDomain GlobalTheory.IndefiniteRowSideFullHecke.PeriodLowerBounds
namespace GlobalTheory.ExpAtTypePrimes
theorem _root_.solution {D : D7} {u : D.what₂.Word} {μ : D.what₂.Tup} {w : D.what₂.places.Pl} {φ : (D.div.Nu u).V}
    {F : D.what₂.Amb μ} {s s' : ℝ} (hs : s' ≤ s) (h : PerGe_vw D u μ w φ F s) : PerGe_vw D u μ w φ F s' :=
  let ⟨y, hy, hv⟩ := h
  ⟨y, hy, hv.imp id fun h1 => hs.trans h1⟩
end GlobalTheory.ExpAtTypePrimes
