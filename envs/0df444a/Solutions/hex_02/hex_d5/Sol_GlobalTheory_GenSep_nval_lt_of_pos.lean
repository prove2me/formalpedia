-- Prove2me | solution 1 for GlobalTheory.GenSep.nval_lt_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:22:52.675984+00:00
-- url     : https://prove2.me/submissions/11acd062-6b5b-456e-ac22-ea0701c75a10

import Mathlib
import Definitions.hex_c0.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegXInst
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocRingPf
import Definitions.hex_f2.hex_4a.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieInst
import Definitions.hex_8c.hex_87.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtPf
import Definitions.hex_1e.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_PtOfSPf
import Definitions.hex_86.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_SecPtRed
import Definitions.hex_84.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompFin
import Definitions.hex_ae.hex_4b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_AlgebraMapOLInjective
import Definitions.hex_4e.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FinrankHostDivTwo
import Definitions.hex_35.hex_04.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CountQAtStGenericSectionPrimes
import Definitions.hex_97.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_AlgebraMapMemMax
import Definitions.hex_e0.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GenericSectionPointsInequivalentValuations
import Theorems.hex_14.hex_3d.Thm_GlobalTheory_GenSep_valT_apply
import Theorems.hex_a4.hex_bc.Thm_Formalism_L2_Pj_nval_of_ne
import Theorems.hex_87.hex_1d.Thm_Formalism_L2_Pj_nval_zero
import Theorems.hex_59.hex_72.Thm_Formalism_L2_Pj_vV_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.T0
open GlobalTheory GlobalTheory.GenSep
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {E : PtExt X} {hM : IntAtExt X E}
  {ka wL wF : WeightFamilies.Wt D j} {G : GlobalFamilyData (xplus X E hM) ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)}
namespace GlobalTheory.GenSep
theorem _root_.solution (T : CDVR) {a b : T.Fr} (hb : b ≠ 0) (ha : 0 < valT T a) :
    nval T.V 1 b < nval T.V 1 (a * b) := by
  by_cases h0 : a = 0
  · rw [h0, zero_mul, nval_zero, nval_of_ne hb]
    exact EReal.coe_lt_top _
  rw [valT_apply T h0] at ha
  have ha' : (0 : ℤ) < vV T.V a := by exact_mod_cast ha
  rw [nval_of_ne hb, nval_of_ne (mul_ne_zero h0 hb), vV_mul h0 hb, EReal.coe_lt_coe_iff]
  have : (0 : ℝ) < vV T.V a := by exact_mod_cast ha'
  push_cast
  linarith
end GlobalTheory.GenSep
