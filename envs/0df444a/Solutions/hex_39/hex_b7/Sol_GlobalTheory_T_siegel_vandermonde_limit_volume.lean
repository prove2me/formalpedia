-- Prove2me | solution 1 for GlobalTheory.T.siegel_vandermonde_limit_volume
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T17:51:03.708957+00:00
-- url     : https://prove2.me/submissions/e642a9d9-5c18-40dd-9523-838fcc470ebc

import Mathlib
import Definitions.hex_55.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelVandermondeLimitVolume
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_3b.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveV
import Definitions.hex_16.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelVandermondeLimitVolumeStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_27.hex_ce.Thm_GlobalTheory_BcFib_tendsto_sieg_sub_vdmVal
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open GlobalTheory.CovTestDR
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Hypotheses2 → HypothesesH → RegularAlteration → GlobalTheory.IndefiniteRowSideFullHecke.ZeroSectionBase.Ch2HodgeVanishes → OnObj fun _ O _ _ _ _ => Tendsto (fun R : ℝ => sieg O.Y ∅ R - vdmVal O.Y R) atTop (𝓝 (O.Y.vol * bcFl O.Y)) := by
  first | exact @GlobalTheory.BcFib.tendsto_sieg_sub_vdmVal | exact GlobalTheory.BcFib.tendsto_sieg_sub_vdmVal | (intros; apply GlobalTheory.BcFib.tendsto_sieg_sub_vdmVal <;> assumption)
end _root_.GlobalTheory.T
