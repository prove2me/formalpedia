-- Prove2me | solution 1 for PositivityTheory.HtPt.Cb.Lz_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:42:03.05663+00:00
-- url     : https://prove2.me/submissions/3f0439b1-62a4-4486-83d9-e423be55b2fb

import Definitions.hex_28.hex_38.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbFrob
import Definitions.hex_9e.hex_a8.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbAlpha
import Theorems.hex_81.hex_a5.Thm_PositivityTheory_HtPt_Cb_d2
import Theorems.hex_3a.hex_87.Thm_PositivityTheory_HtPt_Cb_dcomp_ne
import Theorems.hex_8b.hex_56.Thm_PositivityTheory_HtPt_Cb_dpt
import Theorems.hex_71.hex_80.Thm_PositivityTheory_HtPt_Cb_germCompOne_identityPoint_left
import Theorems.hex_65.hex_7d.Thm_PositivityTheory_HtPt_Cb_scl_apply
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PositivityTheory.HtPt.Cb.scl_apply



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Cb
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open ReciprocityTheory.ChartRestriction.G.TB
variable {R : Type} [CommRing R] {d : ℕ}
namespace PositivityTheory.HtPt.Cb
theorem _root_.solution {φ : Pt R 1 d} (hφ : Z φ) (j : Fin d) (f : PS R 2 d) :
    Lz j (ev (n := 2) ![comp1 φ (pt R d 0), pt R d 1] f) = ev ![φ] (Lz j f) := by
  have hb : ZZ (n := 1) ![pt R d 0, (0 : Pt R 1 d)] := ZZ_cons (Z_pt 0) (ZZ_cons Z_zero ZZ_nil)
  have hφ' : ZZ ![φ] := ZZ_cons hφ ZZ_nil
  have h01 : ((0 : Fin 2) = 1) ↔ False := by decide
  simp only [Lz]
  rw [d2 (Z_comp1 hφ (Z_pt 0)) (Z_pt 1)]
  simp only [dcomp_ne (show (0 : Fin 2) ≠ 1 by decide), dpt, mul_zero, Finset.sum_const_zero,
    zero_add, Prod.mk.injEq, true_and, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [ev2 hb (Z_comp1 hφ (Z_pt 0)) (Z_pt 1), ev2 hφ' (Z_pt 0) Z_zero, ep_comp1 φ hb (Z_pt 0),
    ep_pt hb, ep_pt hb, ep_pt hφ', ep_zero hφ']
  simp [germCompOne_identityPoint_left]
end PositivityTheory.HtPt.Cb
