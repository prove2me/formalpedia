-- Prove2me | solution 1 for GlobalTheory.T.colonIdeal_frobenius_le_map_expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T18:09:03.56707+00:00
-- url     : https://prove2.me/submissions/a5688c2f-e337-4ef1-8bf2-c8f1a7bcf2e8

import Mathlib
import Definitions.hex_3f.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ColonIdealFrobeniusLeMapExpand
import Definitions.hex_06.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapMemA
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_c3.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowerSeriesExistsUniqueDecompOverFrobeniusLikeEnStatement
import Definitions.hex_82.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ColonIdealFrobeniusLeMapExpandStatement
import Theorems.hex_73.hex_b4.Thm_GlobalTheory_LiftCoker_colon_map_frob_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK Matrix GlobalTheory.LiftCoker
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] (l : ℕ) [Fact l.Prime] (ι κ : Type) [Fintype ι] [Fintype κ] (G : Matrix κ ι K⟦X⟧), colon O K (G.map (frob K l)) ≤ (colon O K G).map (PowerSeries.expand l (Fact.out : l.Prime).ne_zero) := by
  first | exact @GlobalTheory.LiftCoker.colon_map_frob_le | exact GlobalTheory.LiftCoker.colon_map_frob_le | (intros; apply GlobalTheory.LiftCoker.colon_map_frob_le <;> assumption)
end _root_.GlobalTheory.T
