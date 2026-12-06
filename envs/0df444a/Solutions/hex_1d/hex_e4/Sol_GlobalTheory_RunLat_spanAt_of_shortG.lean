-- Prove2me | solution 1 for GlobalTheory.RunLat.spanAt_of_shortG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:35:48.030525+00:00
-- url     : https://prove2.me/submissions/96054f22-a50c-4cca-bc20-006a509fbfbe

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_cf.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SpanInst
import Definitions.hex_37.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFormsFiniteDimensionalOf
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_bf.hex_53.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieUpA
import Definitions.hex_0a.hex_f6.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AdmissibleModuleIffLatticeQuotients
import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_f8.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GamAtOfLawsCore
import Definitions.hex_c8.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_WeightModuleIsLatticeOfShortSeriesSpan
import Definitions.hex_e5.hex_22.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LatAtAndSpanAtOfHypC
import Theorems.hex_45.hex_6a.Thm_GlobalTheory_RunLat_thc_le_shortTh
import Theorems.hex_f2.hex_2d.Thm_GlobalTheory_DominatesStalk_eq_top_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps GlobalTheory
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory GlobalTheory.RunLat
namespace GlobalTheory.RunLat
theorem _root_.solution {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : WeightAlgebra.PJ D B P j)
    (s : 𝓞 B.KO) (w : WeightFamilies.Wt D j) (β : ℝ) (h : WeightAlgebra.ShortG X w (X.Thc s w) β) : PullbackSections.SpanAt X w := by

  obtain ⟨Sh, hSh, hspan, -⟩ := h
  show Submodule.span _ _ = ⊤
  rw [eq_top_iff, ← hspan]
  exact Submodule.span_mono fun x hx => thc_le_shortTh X s w (hSh hx)
end GlobalTheory.RunLat
