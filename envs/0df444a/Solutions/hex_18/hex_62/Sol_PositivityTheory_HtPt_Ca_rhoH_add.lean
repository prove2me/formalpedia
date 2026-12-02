-- Prove2me | solution 1 for PositivityTheory.HtPt.Ca.rhoH_add
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:08:04.474828+00:00
-- url     : https://prove2.me/submissions/ffffb6b7-b638-4189-8b95-482c5b5196a1

import Theorems.hex_ad.hex_f6.Thm_PositivityTheory_HtPt_Ca_ZZa
import Theorems.hex_0d.hex_39.Thm_PositivityTheory_HtPt_Ca_ZZb
import Theorems.hex_22.hex_a8.Thm_PositivityTheory_HtPt_Ca_eval3_axiom_zero
import Theorems.hex_0f.hex_21.Thm_PositivityTheory_HtPt_Ca_eval3_axiom_two
import Theorems.hex_11.hex_a1.Thm_PositivityTheory_HtPt_Ca_Z_comp1
import Theorems.hex_c3.hex_4c.Thm_PositivityTheory_HtPt_Ca_Z_pt
import Theorems.hex_b6.hex_77.Thm_PositivityTheory_HtPt_Ca_Z_zero
import Theorems.hex_a1.hex_e5.Thm_PositivityTheory_HtPt_Ca_ev_ev
import Theorems.hex_8a.hex_38.Thm_PositivityTheory_HtPt_Ca_evalPoints_comp
import Theorems.hex_ec.hex_fd.Thm_PositivityTheory_HtPt_Ca_evalPoints_coordinatePoint
import Theorems.hex_dd.hex_16.Thm_PositivityTheory_HtPt_Ca_germComp1_zero_of_noConstantCoeff
import Theorems.hex_52.hex_81.Thm_PositivityTheory_HtPt_Ca_zero_constant_triple
import Theorems.hex_92.hex_c9.Thm_PositivityTheory_HtPt_Ca_axOne_xzz
import Theorems.hex_a0.hex_4d.Thm_PositivityTheory_HtPt_Ca_ax_ad
import Theorems.hex_fe.hex_15.Thm_PositivityTheory_HtPt_Ca_ax3_ph1
import Theorems.hex_21.hex_a4.Thm_PositivityTheory_HtPt_Ca_ax3_ph2
import Theorems.hex_07.hex_4c.Thm_PositivityTheory_HtPt_Ca_bil_mul_left
import Theorems.hex_61.hex_10.Thm_PositivityTheory_HtPt_Ca_axOne_mul
import Theorems.hex_23.hex_24.Thm_PositivityTheory_HtPt_Ca_bilinear_part_ax3
import Theorems.hex_c7.hex_1f.Thm_PositivityTheory_HtPt_Ca_rho_add
import Definitions.hex_10.hex_27.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Comp1IdentityLeft
import Definitions.hex_af.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CanonA
import Definitions.hex_e9.hex_d0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_BilinearPartAx3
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
variable {R : Type} [CommRing R] {d : ℕ}
variable {O : Type} [CommRing O] [StarRing O]
private theorem max_a3b_axOne_xxz {f : PS R 3 d} (hf : Ax3 f) {φ ψ : Pt R 1 d} (hφ : Z φ) (hψ : Z ψ) :
    AxOne (ev (n := 2) ![comp1 φ (pt R d 0), comp1 ψ (pt R d 0), pt R d 1] f) := by
  have ha : ZZ (![comp1 φ (pt R d 0), comp1 ψ (pt R d 0), pt R d 1] : Fin 3 → Pt R 2 d) :=
    zero_constant_triple (Z_comp1 hφ (Z_pt 0)) (Z_comp1 hψ (Z_pt 0)) (Z_pt 1)
  constructor
  · rw [PositivityTheory.HtPt.Ca.ev_ev ha ZZa]
    convert eval3_axiom_zero hf.1 (Z_zero (R := R) (d := d) (n := 1))
      (Z_pt (R := R) (d := d) (n := 1) 0) using 2
    funext j
    fin_cases j <;> simp [evalPoints_comp ZZa, evalPoints_coordinatePoint ZZa,
      germComp1_zero_of_noConstantCoeff hφ, germComp1_zero_of_noConstantCoeff hψ, Z_pt]
  · rw [PositivityTheory.HtPt.Ca.ev_ev ha ZZb]
    convert eval3_axiom_two hf.2.2 (Z_comp1 hφ (Z_pt (R := R) (d := d) (n := 1) 0))
      (Z_comp1 hψ (Z_pt (R := R) (d := d) (n := 1) 0)) using 2
    funext j
    fin_cases j <;> simp [evalPoints_comp ZZb, evalPoints_coordinatePoint ZZb, Z_pt]

private theorem max_a3b_bil_ad_add (B : FB R d O) (a b : O) : bil (B.ad (a + b)) 1 1 = bil (B.ad a) 1 1 + bil (B.ad b) 1 1 := by
  have ha : Z (B.A.act a) := B.A.const a
  have hb : Z (B.A.act b) := B.A.const b
  have hsa : Z (B.A.act (star a)) := B.A.const (star a)
  have hsb : Z (B.A.act (star b)) := B.A.const (star b)
  have hl := max_a3b_axOne_xxz (ax3_ph1 B) ha hb
  have hr := axOne_xzz (ax3_ph2 B) hsa hsb
  have hzl := bilinear_part_ax3 (ax3_ph1 B)
    (zero_constant_triple (Z_comp1 ha (Z_pt 0)) (Z_comp1 hb (Z_pt 0)) (Z_pt 1))
  have hzr := bilinear_part_ax3 (ax3_ph2 B)
    (zero_constant_triple (Z_pt 0) (Z_comp1 hsa (Z_pt 1)) (Z_comp1 hsb (Z_pt 1)))
  have h := congrArg (fun f : PS R 2 d => bil f 1 1) (B.ad_add a b)
  rw [bil_mul_left hl (ax_ad B (a + b)),
    bil_mul_left (axOne_mul (ax_ad B a) (ax_ad B b)) hr,
    bil_mul_left (ax_ad B a) (ax_ad B b), hzl, hzr, zero_add, add_zero] at h
  exact h

theorem solution (B : FB R d O) (a b : O) : rhoH B (a + b) = rhoH B a + rhoH B b := by
  apply LinearMap.ext
  rintro ⟨u, v⟩
  refine Prod.ext ?_ ?_
  · simp [rhoH, rho_add, Matrix.add_mulVec]
  · simp [rhoH, rho_add, star_add, max_a3b_bil_ad_add, Matrix.transpose_add, Matrix.add_mulVec]
    abel

