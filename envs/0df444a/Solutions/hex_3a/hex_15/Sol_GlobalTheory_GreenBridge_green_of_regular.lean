-- Prove2me | solution 1 for GlobalTheory.GreenBridge.green_of_regular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:53:06.847999+00:00
-- url     : https://prove2.me/submissions/256c31f2-408c-40f3-a987-9db566c1e154

import Mathlib
import Definitions.hex_13.hex_d4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenRegularCharacters_7e37b0d3a96055e0
import Definitions.hex_58.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalCharExistsOfGreen
import Definitions.hex_f3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixedMemRange
import Definitions.hex_49.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumRangeEqRoots
import Theorems.hex_13.hex_da.Thm_GlobalTheory_GreenBridge_th_apply
import Theorems.hex_df.hex_1f.Thm_GlobalTheory_GreenBridge_unit_pow
import Theorems.hex_7f.hex_3d.Thm_GlobalTheory_GreenBridge_th_pow
import Theorems.hex_f9.hex_ff.Thm_GlobalTheory_GreenBridge_th_inj
import Theorems.hex_a9.hex_13.Thm_GlobalTheory_GreenBridge_th_surj
import Theorems.hex_0e.hex_63.Thm_GlobalTheory_GreenBridge_mem_rootsBar_iff
import Theorems.hex_85.hex_9f.Thm_GlobalTheory_GreenBridge_root_pow
import Theorems.hex_8a.hex_d2.Thm_GlobalTheory_GreenBridge_pow_inj
import Theorems.hex_12.hex_f9.Thm_GlobalTheory_GreenBridge_rootOf_spec
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_GreenBridge_root_unit
import Theorems.hex_b2.hex_e5.Thm_GlobalTheory_GreenBridge_regular_iff
import Theorems.hex_89.hex_d0.Thm_GlobalTheory_GreenBridge_sum_range_eq_roots
import Theorems.hex_ee.hex_63.Thm_GlobalTheory_GreenBridge_thetaOf_pow
import Theorems.hex_ad.hex_dd.Thm_Formalism_DivisionValues_RationalHermitianForm_det_ne_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_a1.hex_cc.Thm_Formalism_L2_DIV_IsAbsIrrChar_isIntegral
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_c8.Thm_GlobalTheory_GreenExists_pow_eq_self_iff
import Theorems.hex_fa.hex_0e.Thm_GlobalTheory_GreenExists_rootsBar_eq
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GreenBridge
open Polynomial Formalism.CyclotomicNorms GlobalTheory.GLq
open scoped Classical
variable {g : ℕ} [hg : Fact g.Prime]
namespace GlobalTheory.GreenBridge
theorem _root_.solution (hG : GlobalTheory.Published.GreenRegularCharacters) : GlobalTheory.GLq.Green := by
  intro g hg L d hd
  obtain ⟨τG, h1, h2, h3⟩ := hG g d hd (KK g d) (GaloisField.finrank g hd.ne')
  have hreg : ∀ P, IsPrimeLab d P → GlobalTheory.Published.IsRegularChar g d (th L hd (rootOf P)) := fun P hP => by
    have hx := rootOf_spec hP
    refine (regular_iff L hd (root_unit hP hx)).2 fun i j hi hj e => ?_
    exact pow_inj hP.2.1 hx (hP.2.2.2 ▸ hi) (hP.2.2.2 ▸ hj) e
  refine ⟨fun P => τG (th L hd (rootOf P)), fun P hP => ?_, fun P P' hP hP' e => ?_, fun χ hχ => ?_⟩
  · obtain ⟨hc, hdeg, hval⟩ := h1 _ (hreg P hP)
    refine ⟨⟨hP, hc, fun x hxP y hy z hz => ?_⟩, hdeg⟩
    set x0 := rootOf P with hx0def
    have hx0 := rootOf_spec hP
    have hx0u := root_unit hP hx0
    set f := (y : Mt g d).charpoly with hfdef
    have hnd : f.natDegree = d := by simp [hfdef]
    have hz' : aeval z f = 0 := (mem_rootsBar_iff hy.ne_zero).1 hz
    have hc0 : f.coeff 0 ≠ 0 := by
      intro h0
      have h1' := Matrix.det_eq_sign_charpoly_coeff (y : Mt g d)
      rw [← hfdef, h0, mul_zero] at h1'
      exact y.det_ne_zero h1'
    have hPf : IsPrimeLab d f := ⟨Matrix.charpoly_monic _, hy, hc0, hnd⟩
    have hzu := root_unit hPf hz'
    obtain ⟨k, hk⟩ := exists_emb_eq hd (pow_self_of hzu)
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [map_zero] at hk
      exact ne_zero_of hd hzu hk.symm
    have hka : aeval ((Units.mk0 k hk0 : (KK g d)ˣ) : KK g d) f = 0 := by
      refine emb_injective d ?_
      rw [map_zero, Units.val_mk0, ← aeval_algHom_apply, hk, hz']
    show τG (th L hd x0) y = _
    rw [hval y hy _ hka]
    congr 1
    have hxP' : x ∈ (Finset.range P.natDegree).val.map fun i => x0 ^ g ^ i := by
      rw [← GlobalTheory.GreenExists.rootsBar_eq hP.2.1 hx0]; exact hxP
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hxP'
    have s1 := sum_range_eq_roots hy hz' (thetaOf L d x0)
    have s2 := sum_range_eq_roots hy (root_pow hz' j) (thetaOf L d x0)
    rw [hnd] at s1 s2
    calc ∑ i ∈ Finset.range d, (((th L hd x0) (Units.mk0 k hk0 ^ g ^ i) : ℂˣ) : ℂ)
        = ∑ i ∈ Finset.range d, thetaOf L d x0 (z ^ g ^ i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [th_apply L hd hx0u, Units.val_pow_eq_pow_val, map_pow, Units.val_mk0, hk]
      _ = ∑ i ∈ Finset.range d, thetaOf L d x0 ((z ^ g ^ j) ^ g ^ i) := s1.trans s2.symm
      _ = ∑ i ∈ Finset.range d, thetaOf L d (x0 ^ g ^ j) (z ^ g ^ i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [thetaOf_pow L hd hx0u (unit_pow hzu _), ← pow_mul, ← pow_mul, mul_comm]
  · have hx := rootOf_spec hP
    have hx' := rootOf_spec hP'
    obtain ⟨i, -, hi⟩ := (h2 _ _ (hreg P hP) (hreg P' hP')).1 e
    rw [← th_pow L hd (root_unit hP hx)] at hi
    have hxe := th_inj L hd (root_unit hP' hx') (unit_pow (root_unit hP hx) _) hi
    have hr : aeval (rootOf P') P = 0 := by rw [hxe]; exact root_pow hx i
    exact (minpoly.eq_of_irreducible_of_monic hP.2.1 hr hP.1).trans
      (minpoly.eq_of_irreducible_of_monic hP'.2.1 hx' hP'.1).symm
  · obtain ⟨θ, hθ, rfl⟩ := h3 χ hχ
    obtain ⟨x, hx, rfl⟩ := th_surj L hd θ
    have hreg' := (regular_iff L hd hx).1 hθ
    have hint : IsIntegral (ZMod g) x := Algebra.IsIntegral.isIntegral x
    set P := minpoly (ZMod g) x with hPdef
    have hPirr : Irreducible P := minpoly.irreducible hint
    have hPx : aeval x P = 0 := minpoly.aeval _ _
    have hkd : P.natDegree ∣ d := (GlobalTheory.GreenExists.pow_eq_self_iff hPirr hPx d).1 (pow_self_of hx)
    have hkpos : 0 < P.natDegree := minpoly.natDegree_pos hint
    have hself : x ^ g ^ P.natDegree = x := (GlobalTheory.GreenExists.pow_eq_self_iff hPirr hPx _).2 dvd_rfl
    have hk : P.natDegree = d := by
      refine le_antisymm (Nat.le_of_dvd hd hkd) (not_lt.1 fun hlt => ?_)
      have := hreg' _ 0 hlt hd (by rw [pow_zero, pow_one]; exact hself)
      omega
    have hPL : IsPrimeLab d P :=
      ⟨minpoly.monic hint, hPirr, minpoly.coeff_zero_ne_zero hint (ne_zero_of hd hx), hk⟩
    refine ⟨P, hPL, ?_⟩
    have hm : rootOf P ∈ (Finset.range P.natDegree).val.map fun i => x ^ g ^ i := by
      rw [← GlobalTheory.GreenExists.rootsBar_eq hPirr hPx]
      exact (mem_rootsBar_iff hPirr.ne_zero).2 (rootOf_spec hPL)
    obtain ⟨j, hj, hjx⟩ := Multiset.mem_map.1 hm
    have hj' : j < d := hk ▸ Finset.mem_range.1 (Finset.mem_def.2 hj)
    show τG (th L hd x) = τG (th L hd (rootOf P))
    exact (h2 _ _ hθ (hreg P hPL)).2 ⟨j, hj', by rw [← hjx, th_pow L hd hx]⟩
end GlobalTheory.GreenBridge
