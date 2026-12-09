-- Prove2me | solution 1 for GlobalTheory.SecGlueInt.val_bor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T17:39:16.298585+00:00
-- url     : https://prove2.me/submissions/f2a4ca19-d286-48fd-af9c-8e18ded76130

import Mathlib
import Definitions.hex_1f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KchMul
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_c1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ValuesEqOfCommonPoint
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsSectionOfGenericValuesRegularOnCharts
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_ad.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntegerExponentSectionOfChartRegular
import Theorems.hex_51.hex_0e.Thm_GlobalTheory_SecGlueInt_zchar_mul
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_98.hex_98.Thm_GlobalTheory_LocTriv_comp_eq
import Theorems.hex_14.hex_25.Thm_GlobalTheory_Reg_BorelGroupoid_frBor_groupoid
import Theorems.hex_e4.hex_10.Thm_GlobalTheory_Reg_ChartCompat_away_inj
import Theorems.hex_8c.hex_48.Thm_GlobalTheory_Reg_ChartCompat_away_lift
import Theorems.hex_29.hex_cb.Thm_GlobalTheory_Reg_ChartCompat_comp_eq
import Theorems.hex_b7.hex_25.Thm_GlobalTheory_Reg_SecGlue_chart_comp
import Theorems.hex_20.hex_63.Thm_GlobalTheory_Reg_SecGlue_eq_of_fields
import Theorems.hex_27.hex_09.Thm_GlobalTheory_SS_Extends_comp_eq
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d8.hex_71.Thm_GlobalTheory_ZV_ActsBy_comp_eq
import Theorems.hex_fe.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_TB_JGPf_comp_eq
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open GlobalTheory GlobalTheory.SecGlueInt
open GlobalTheory.Reg.ChartCompat (comp_eq away_lift away_inj)
open GlobalTheory.Reg.SecGlue (chart_comp eq_of_fields)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable {h : GenFrEx Xo c} {e : Ix Dw → ℤ} {b : ∀ Z : Comp Xo c, Om Z}
  (hb : ∀ C : FChart h, zchar e C.t * b C.Z ∈ C.R)
namespace GlobalTheory.SecGlueInt
theorem _root_.solution {S : Type} [CommRing S] [Algebra c.F S] {t : Ix Dw → Sˣ} {y y' : FrPt Xo c S}
    (hy : FrBor t y y') {v : S} (h1 : Val hb y v) : Val hb y' (zchar e t * v) := by
  obtain ⟨C, ψ, z, t₀, hz, ht, rfl⟩ := h1
  refine ⟨C, ψ, z, t₀ * t, hz, (GlobalTheory.Reg.BorelGroupoid.frBor_groupoid E H Dw l Xo c S).2.1 _ _ _ _ _ ht hy, ?_⟩
  rw [zchar_mul]; ring
end GlobalTheory.SecGlueInt
