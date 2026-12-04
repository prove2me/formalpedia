-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.DC.sw_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:14:58.957021+00:00
-- url     : https://prove2.me/submissions/a774fce5-efdd-4ae8-844a-fc097396099e

import Definitions.hex_0f.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPolyRadialCut
import Definitions.hex_24.hex_b0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheSectionStab
import Definitions.hex_52.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomAtGq
import Definitions.hex_cd.hex_8d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoFrameLoc
import Definitions.hex_ae.hex_cb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRDatumConst
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_53.hex_02.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_hc2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.DC
open Formalism.FourierDecayAlt.B2 Formalism.FourierDecayAlt.P.SettingConstruction Formalism.FourierDecayAlt.P.TwoByOneBlock Formalism.FourierDecayAlt.P.TheSec Formalism.FourierDecayAlt.P.TheSecStab
variable {k : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.DC
theorem _root_.solution (hk : 1 ≤ k) {T T' : ℝ} (hT : 0 < T) (hT' : 0 < T') {ζ : ℂ} (hζ : T * T' < Complex.normSq ζ) :
    sZ T T' ζ * sZ T T' ζ = wZ T T' ζ * star (wZ T T' ζ) - 1 := by
  have hTT : 0 < T * T' := mul_pos hT hT'
  have harg : 0 ≤ Complex.normSq ζ / (T * T') - 1 := by
    rw [sub_nonneg, le_div_iff₀ hTT]
    linarith
  have hcpos : 0 < Real.sqrt T * Real.sqrt T' := mul_pos (Real.sqrt_pos.2 hT) (Real.sqrt_pos.2 hT')
  have hc2 : (Real.sqrt T * Real.sqrt T') ^ 2 = T * T' := by
    rw [mul_pow, Real.sq_sqrt hT.le, Real.sq_sqrt hT'.le]
  unfold sZ wZ
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt harg]
  rw [star_mul', star_neg, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [show (-(((Real.sqrt T * Real.sqrt T' : ℝ) : ℂ))⁻¹ * ζ) * (-(((Real.sqrt T * Real.sqrt T' : ℝ) : ℂ))⁻¹ * (starRingEnd ℂ) ζ)
      = ((((Real.sqrt T * Real.sqrt T') ^ 2 : ℝ) : ℂ))⁻¹ * (ζ * (starRingEnd ℂ) ζ) by push_cast; ring,
    Complex.mul_conj, hc2]
  push_cast
  ring
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.DC
