-- Prove2me | solution 1 for PositivityTheory.HtPt.Ca.axOne_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T05:28:38.059098+00:00
-- url     : https://prove2.me/submissions/a95c3c8a-890d-470d-bf04-b33a13089eef

import Definitions.hex_74.hex_fe.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GermCompOneAssocOfConstantCoeffZero
import Definitions.hex_10.hex_27.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Comp1IdentityLeft
import Theorems.hex_ad.hex_f6.Thm_PositivityTheory_HtPt_Ca_ZZa
import Theorems.hex_0d.hex_39.Thm_PositivityTheory_HtPt_Ca_ZZb
import Theorems.hex_57.hex_13.Thm_PositivityTheory_HtPt_Ca_ax_left
import Theorems.hex_94.hex_da.Thm_PositivityTheory_HtPt_Ca_ax_right
import Theorems.hex_24.hex_34.Thm_P2M_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_coeff_ev_swap__ca766616f6db
import Theorems.hex_11.hex_a1.Thm_PositivityTheory_HtPt_Ca_Z_comp1
import Theorems.hex_c3.hex_4c.Thm_PositivityTheory_HtPt_Ca_Z_pt
import Theorems.hex_f3.hex_2b.Thm_PositivityTheory_HtPt_Ca_cechDeRhamTotalCocyclesTwo
import Theorems.hex_a1.hex_e5.Thm_PositivityTheory_HtPt_Ca_ev_ev
import Theorems.hex_8a.hex_38.Thm_PositivityTheory_HtPt_Ca_evalPoints_comp
import Theorems.hex_ec.hex_fd.Thm_PositivityTheory_HtPt_Ca_evalPoints_coordinatePoint
import Theorems.hex_dd.hex_16.Thm_PositivityTheory_HtPt_Ca_germComp1_zero_of_noConstantCoeff
import Theorems.hex_1f.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_TB_ChartChgPfTP_ev_ev
import Theorems.hex_c6.hex_7a.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_coeff_ev_zero_left
import Theorems.hex_6b.hex_8d.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_coeff_ev_zero_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ca
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open ReciprocityTheory.ChartRestriction.G.TB.WickVanishing (eXv eZ swE coeff_ev_zero_left coeff_ev_zero_right coeff_ev_swap')
variable {R : Type} [CommRing R] {d : ℕ}
namespace PositivityTheory.HtPt.Ca
theorem _root_.solution {f : PS R 2 d} (hf : AxOne f) {φ ψ : Pt R 1 d} (hφ : Z φ) (hψ : Z ψ) :
    AxOne (ev (n := 2) ![comp1 φ (pt R d 0), comp1 ψ (pt R d 1)] f) := by
  have ha : ZZ (![comp1 φ (pt R d 0), comp1 ψ (pt R d 1)] : Fin 2 → Pt R 2 d) :=
    cechDeRhamTotalCocyclesTwo (Z_comp1 hφ (Z_pt 0)) (Z_comp1 hψ (Z_pt 1))
  constructor
  · rw [ev_ev ha ZZa]
    convert ax_left hf (Z_comp1 hψ (Z_pt (n := 1) (d := d) (R := R) 0)) using 2
    funext j
    fin_cases j <;> simp [evalPoints_comp ZZa, evalPoints_coordinatePoint ZZa, germComp1_zero_of_noConstantCoeff hφ, Z_pt]
  · rw [ev_ev ha ZZb]
    convert ax_right hf (Z_comp1 hφ (Z_pt (n := 1) (d := d) (R := R) 0)) using 2
    funext j
    fin_cases j <;> simp [evalPoints_comp ZZb, evalPoints_coordinatePoint ZZb, germComp1_zero_of_noConstantCoeff hψ, Z_pt]
end PositivityTheory.HtPt.Ca
