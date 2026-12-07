-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.WeightCoefficients.lintegral_rhoB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:11:42.901373+00:00
-- url     : https://prove2.me/submissions/2771d1e3-7eeb-4308-8237-a2946c040d55

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_0d.hex_bf.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_WeightCoefficients
import Theorems.hex_4b.hex_15.Thm_PositivityTheory_AdelicQuotientData_WeightCoefficients_meas_blkU
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.WeightCoefficients
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}
namespace PositivityTheory.AdelicQuotientData.WeightCoefficients
theorem _root_.solution {m : ℕ} {Φ : GA E k → ℝ≥0∞} (hΦ : Measurable Φ) (g : GA E k) :
    ∫⁻ r, Φ (r * g) ∂rhoB m = ∫⁻ x in vecDomain E (UnipotentBlockColumnIndex k m m), Φ (blkU x * g) ∂vecMeasure E (UnipotentBlockColumnIndex k m m) :=
  lintegral_map (hΦ.comp (measurable_mul_const g)) (meas_blkU m)
end PositivityTheory.AdelicQuotientData.WeightCoefficients
