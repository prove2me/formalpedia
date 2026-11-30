-- Prove2me | solution 1 for Formalism.L2.SG.Count.points_bound_of_volumeCountGeometryConditions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:47:42.605772+00:00
-- url     : https://prove2.me/submissions/baae231a-ddca-45fa-ba75-e0d1df19cb7b

import Definitions.hex_c6.hex_49.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures
import Definitions.hex_d2.hex_7a.Def_Formalism_FlagUnipotentLattices_FinalTr
import Definitions.hex_88.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_FoldBound
import Definitions.hex_93.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_GgExistsAddCharNeOne
import Definitions.hex_7d.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_RowsDef
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_3b.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ExplicitFormulaBoundHolds
import Theorems.hex_95.hex_e7.Thm_Formalism_L2_SG_Count_explicit_formula_bound_holds
import Theorems.hex_99.hex_0c.Thm_Formalism_MainNotions_LeviCoordinates_packet_bound_of_volume_count_geometry
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Count
open MeasureTheory NumberField
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma Formalism.MainNotions.LeviCoordinates Formalism.L2.SG
namespace Formalism.L2.SG.Count
theorem _root_.solution : ∃ c' cb : ℝ, 0 < c' ∧ 0 < cb ∧ ∀ Cd Cq Cv A Cb cε : ℝ, 1 ≤ Cd → 0 ≤ Cq → 16 * Cq ≤ Cd →
    1 ≤ Cv → 1 ≤ A → 0 < cε → cε ≤ 1 / 90000 →
    ∃ (n₁ : ℕ) (C₂ : ℝ), ∀ (D : Formalism.BasicNotions.D7) (n₀ : ℕ) (C : ℝ), n₁ ≤ n₀ → C₂ ≤ C → adm2 D → DiscreteSeriesDecayBound D →
      LocalProjectorRealPlace D → Conclusion2 D n₀ A Cb → DistTri → VolumeCountGeometryConditions n₀ A C cb cε Cv Cd Cq → PointsLemma D n₀ A C c' cb := by
  obtain ⟨c', cb, hc', hcb, h⟩ := packet_bound_of_volume_count_geometry
  obtain ⟨Cres, -, hres⟩ := explicit_formula_bound_holds
  refine ⟨c', cb, hc', hcb, fun Cd Cq Cv A Cb cε hCd hCq hCC hCv hA hcε hcε2 => ?_⟩
  obtain ⟨n₁, C₂, h⟩ := h Cd Cq Cv Cres A Cb cε hCd hCq hCC hCv hA hcε hcε2
  exact ⟨n₁, C₂, fun D n₀ C hn hC h2 hdec hloc hb htri hS => h D n₀ C hn hC h2 (hres D) hdec hloc hb htri hS⟩
end Formalism.L2.SG.Count
