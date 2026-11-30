-- Prove2me | solution 1 for PositivityTheory.HtPt.Ca.eval3_axiom_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:48:36.897432+00:00
-- url     : https://prove2.me/submissions/81d1c92f-fa71-4eb9-8768-1b8c3c9f356d

import Definitions.hex_74.hex_fe.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GermCompOneAssocOfConstantCoeffZero
import Definitions.hex_10.hex_27.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Comp1IdentityLeft
import Theorems.hex_24.hex_34.Thm_P2M_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_coeff_ev_swap__ca766616f6db
import Theorems.hex_c3.hex_4c.Thm_PositivityTheory_HtPt_Ca_Z_pt
import Theorems.hex_b6.hex_77.Thm_PositivityTheory_HtPt_Ca_Z_zero
import Theorems.hex_f3.hex_2b.Thm_PositivityTheory_HtPt_Ca_cechDeRhamTotalCocyclesTwo
import Theorems.hex_a1.hex_e5.Thm_PositivityTheory_HtPt_Ca_ev_ev
import Theorems.hex_ec.hex_fd.Thm_PositivityTheory_HtPt_Ca_evalPoints_coordinatePoint
import Theorems.hex_6c.hex_09.Thm_PositivityTheory_HtPt_Ca_evalPoints_zero
import Theorems.hex_52.hex_81.Thm_PositivityTheory_HtPt_Ca_zero_constant_triple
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
variable {O : Type} [CommRing O] [StarRing O]
namespace PositivityTheory.HtPt.Ca
theorem _root_.solution {f : PS R 3 d} (hf : ev (n := 2) ![0, pt R d 0, pt R d 1] f = 1) {n : ℕ} {a b : Pt R n d}
    (ha : Z a) (hb : Z b) : ev ![0, a, b] f = 1 := by
  have h := ev_ev (zero_constant_triple Z_zero (Z_pt 0) (Z_pt 1) :
    ZZ (![0, pt R d 0, pt R d 1] : Fin 3 → Pt R 2 d)) (cechDeRhamTotalCocyclesTwo ha hb) f
  rw [hf, ev_one] at h
  rw [h]
  congr 1
  funext j
  fin_cases j <;> simp [evalPoints_zero (cechDeRhamTotalCocyclesTwo ha hb), evalPoints_coordinatePoint (cechDeRhamTotalCocyclesTwo ha hb)]
end PositivityTheory.HtPt.Ca
