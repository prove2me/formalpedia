-- Prove2me | solution 1 for Formalism.MainNotions.DIV.SizeL3bodyF_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:17:44.594015+00:00
-- url     : https://prove2.me/submissions/fa5ddbba-aaf0-4bd4-8ad1-b761beb45006

import Mathlib
import Definitions.hex_d5.hex_36.Def_Formalism_SharpRestriction_Divisibility_FlipOneTwo
import Definitions.hex_49.hex_9b.Def_Formalism_DegreeFormula_PointDegree_FlagDeg
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_fa.hex_c2.Def_Formalism_SharpRestriction_Divisibility_IntegralModelsLocalData
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_81.hex_71.Def_Formalism_GelfandTransference_HadamardGelfand_Transference
import Definitions.hex_28.hex_80.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_LogDiscriminantLeSquareSizeFamily
import Theorems.hex_17.hex_93.Thm_Formalism_MainNotions_DIV_sizes_family_eventually
import Theorems.hex_77.hex_3a.Thm_Formalism_MainNotions_DIV_SizeL3body_of_Set
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
namespace Formalism.MainNotions.DIV
theorem _root_.solution (Cn CP AP Cq C6 : ℝ) (hCn : 0 ≤ Cn) (hSet : placeRankTwoOne.SlopeSettingFamily Fm Cn CP AP Cq)
    (hTu : Formalism.MainNotions.TuSize Fm) :
    ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ _ : Fm.x1 < x, ∀ i : Fm.Ix x,
      ∀ j ∈ SizeData₂.lifts (Fm.D x i),
        (∑ τ : (Fm.D x i).what₂.Tau, DV.wSz (Fm.D x i) j τ *
            (2 * placeRankTwoOne.qS (Fm.D x i) j * (2 * Real.log (placeRankTwoOne.rdK (Fm.D x i)) - Real.log (Fm.D x i).host.rdE))) +
          2 * C6 * placeRankTwoOne.LL0 (Fm.D x i) (Fm.L x i) * placeRankTwoOne.normU (Fm.D x i) j (placeRankTwoOne.wI (Fm.D x i) j) +
            2 * (Fm.L x i).sc.b ≤
          (6 + 8 * max C6 0 * (7 + Cn)) * (Fm.L x i).B0 * Real.log (Real.log (Fm.L x i).sc.x) := by
  obtain ⟨xa, ha⟩ := hSet
  obtain ⟨xb, hb⟩ := sizes_family_eventually Fm hTu
  refine ⟨max xa xb, fun x hx h1 i => ?_⟩
  exact SizeL3body_of_Set _ _ Cn CP AP Cq _ C6 hCn
    (ha x (le_trans (le_max_left _ _) hx) i (Fm.ex x h1 i).kap_def)
    (hb x (le_trans (le_max_right _ _) hx) h1 i)
    (Fm.sizes x h1 i).2.2.2.2.2.2.2.2.2.2.2.2.2.1
end Formalism.MainNotions.DIV
