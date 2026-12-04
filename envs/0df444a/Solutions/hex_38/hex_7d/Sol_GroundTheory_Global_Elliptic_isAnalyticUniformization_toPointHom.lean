-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.isAnalyticUniformization_toPointHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:59:57.552318+00:00
-- url     : https://prove2.me/submissions/3049a719-1856-4a1f-bf3e-e12468ffe2c8

import Mathlib
import Definitions.hex_56.hex_dc.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionIso
import Definitions.hex_22.hex_2c.Def_GroundTheory_GlobalFields_ComplexMultiplication_JInvariantHomothety
import Definitions.hex_d4.hex_8b.Def_GroundTheory_GlobalFields_ComplexMultiplication_EllipticConstant
import Definitions.hex_fc.hex_ad.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformization
import Theorems.hex_90.hex_fa.Thm_GroundTheory_Global_Elliptic_meromorphicOrderAt_derivWeierstrassP
import Theorems.hex_79.hex_ee.Thm_GroundTheory_Global_Elliptic_limPunctured_eq_zero_of_pos
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_64.hex_b7.Thm_GroundTheory_Global_Elliptic_analyticAt_limPunctured
import Theorems.hex_11.hex_af.Thm_GroundTheory_Global_Elliptic_equation_weierstrassP
import Theorems.hex_13.hex_21.Thm_GroundTheory_Global_Elliptic_limPunctured_eq_of_continuousAt
import Theorems.hex_e9.hex_bd.Thm_GroundTheory_Global_Elliptic_torusEquivPoint_mk
import Theorems.hex_c5.hex_0b.Thm_GroundTheory_Global_Elliptic_weierstrassCoeff_one
import Theorems.hex_39.hex_45.Thm_GroundTheory_Global_Elliptic_weierstrassCoeff_two
import Theorems.hex_39.hex_aa.Thm_GroundTheory_Global_Elliptic_weierstrassCoeff_zero
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_9b.hex_69.Thm_P2M_GroundTheory_Global_Elliptic_latticeOfTau____29e4a99442e2
import Theorems.hex_03.hex_77.Thm_P2M_GroundTheory_Global_Elliptic_latticeOfTau____cd64e51b6620
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply
attribute [local simp] GroundTheory.Global.Elliptic.torusEquivPoint_mk
attribute [local simp] GroundTheory.Global.Elliptic.weierstrassCoeff_one
attribute [local simp] GroundTheory.Global.Elliptic.weierstrassCoeff_two
attribute [local simp] GroundTheory.Global.Elliptic.weierstrassCoeff_zero
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] P2M_GroundTheory_Global_Elliptic_latticeOfTau____29e4a99442e2
attribute [local simp] P2M_GroundTheory_Global_Elliptic_latticeOfTau____cd64e51b6620



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Complex Filter Topology Set WeierstrassCurve GroundTheory.Arith.Abelian
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable (L : PeriodPair)
namespace GroundTheory.Global.Elliptic
theorem _root_.solution :
    IsAnalyticUniformization L.lattice (toPointHom L) where
  map_eq_zero_iff z := toPoint_eq_zero_iff
  surjective := toPoint_surjective
  analyticAt_affine z hz := by
    have hz' : z ∉ L.lattice := fun h ↦ hz (toPoint_of_mem h)
    refine ⟨℘[L], fun w ↦ ℘'[L] w / 2, L.analyticOnNhd_weierstrassP z hz',
      (L.analyticOnNhd_derivWeierstrassP z hz').div_const, ?_⟩
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz'] with w hw
    exact ⟨_, toPoint_of_notMem hw⟩
  analyticAt_infinity z hz := by
    have hzL : z ∈ L.lattice := toPoint_eq_zero_iff.1 hz
    set F : ℂ → ℂ := fun w ↦ ℘[L] w / (℘'[L] w / 2)
    set G : ℂ → ℂ := fun w ↦ 1 / (℘'[L] w / 2)
    have hP := L.meromorphic_weierstrassP z
    have hD : MeromorphicAt (fun w ↦ ℘'[L] w / 2) z := (L.meromorphic_derivWeierstrassP z).div
      (MeromorphicAt.const 2 z)
    have oD : meromorphicOrderAt (fun w ↦ ℘'[L] w / 2) z = -3 := by
      have e : (fun w ↦ ℘'[L] w / 2) = (fun _ ↦ (2 : ℂ)⁻¹) * ℘'[L] := by
        funext w; simp only [Pi.mul_apply]; ring
      rw [e, meromorphicOrderAt_mul_of_ne_zero analyticAt_const (by norm_num),
        meromorphicOrderAt_derivWeierstrassP L hzL]
    have hF : MeromorphicAt F z := hP.div hD
    have hG : MeromorphicAt G z := (MeromorphicAt.const 1 z).div hD
    have oF : meromorphicOrderAt F z = 1 := by
      rw [show F = ℘[L] * (fun w ↦ ℘'[L] w / 2)⁻¹ from funext fun w ↦ div_eq_mul_inv _ _,
        meromorphicOrderAt_mul hP hD.inv, meromorphicOrderAt_inv, oD,
        L.order_weierstrassP z hzL]
      rfl
    have oG : meromorphicOrderAt G z = 3 := by
      rw [show G = (fun w ↦ ℘'[L] w / 2)⁻¹ from funext fun w ↦ one_div _,
        meromorphicOrderAt_inv, oD]
      rfl
    have hFz : limPunctured F z = 0 := limPunctured_eq_zero_of_pos (by rw [oF]; exact zero_lt_one)
    have hGz : limPunctured G z = 0 := limPunctured_eq_zero_of_pos (by rw [oG]; norm_num)
    refine ⟨limPunctured F, limPunctured G,
      analyticAt_limPunctured hF (by rw [oF]; exact zero_le_one),
      analyticAt_limPunctured hG (by rw [oG]; norm_num), ?_⟩
    have hne : ∀ᶠ w in 𝓝[≠] z, w ∉ L.lattice ∧ ℘'[L] w / 2 ≠ 0 := by
      refine (eventually_nhdsWithin_iff.2 ?_).and
        ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero hD).1 (by rw [oD]; decide))
      filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds z] with w hw hwz hwL
      exact hw ⟨hwL, hwz⟩
    rw [eventually_nhdsWithin_iff] at hne
    filter_upwards [hne] with w hw
    by_cases hwz : w = z
    · subst hwz
      exact Or.inl ⟨hz, hFz, hGz⟩
    obtain ⟨hwL, hw0⟩ := hw hwz
    have hDa : AnalyticAt ℂ (fun w ↦ ℘'[L] w / 2) w :=
      (L.analyticOnNhd_derivWeierstrassP w hwL).div_const
    have hFw : limPunctured F w = F w := limPunctured_eq_of_continuousAt
      ((L.analyticOnNhd_weierstrassP w hwL).div hDa hw0).continuousAt
    have hGw : limPunctured G w = G w := limPunctured_eq_of_continuousAt
      (analyticAt_const.div hDa hw0).continuousAt
    have hGne : G w ≠ 0 := one_div_ne_zero hw0
    have hw0' : ℘'[L] w ≠ 0 := fun h ↦ hw0 (by rw [h, zero_div])
    have e1 : F w / G w = ℘[L] w := by
      simp only [F, G]; field_simp
    have e2 : 1 / G w = ℘'[L] w / 2 := by
      simp only [G]; field_simp
    refine Or.inr ⟨by rw [hGw]; exact hGne, ?_⟩
    rw [hFw, hGw]
    refine ⟨by rw [e1, e2]; exact WeierstrassCurve.Affine.equation_iff_nonsingular.1 (equation_weierstrassP L hwL), ?_⟩
    show toPoint L w = _
    rw [toPoint_of_notMem hwL]
    exact point_some_congr e1.symm e2.symm
end GroundTheory.Global.Elliptic
