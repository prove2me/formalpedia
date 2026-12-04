-- Prove2me | solution 1 for Formalism.L2.Pj.mem_genRg_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:04:10.406975+00:00
-- url     : https://prove2.me/submissions/e0fbe71d-1042-408d-a6f7-a2b2f614b84a

import Definitions.hex_85.hex_42.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieRecog
import Definitions.hex_21.hex_53.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GGConn
import Definitions.hex_c1.hex_cf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_DivStatementPfLA
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_06.hex_f8.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieGenDense
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_ef.hex_88.Thm_Formalism_L2_Pj_adjoin_weight
import Theorems.hex_0d.hex_b0.Thm_Formalism_L2_Pj_mul_ne_zero_AG
import Theorems.hex_cc.hex_98.Thm_Formalism_L2_Pj_ratio_single
import Theorems.hex_dc.hex_49.Thm_Formalism_L2_Pj_tieRd1
import Theorems.hex_6d.hex_ae.Thm_Formalism_L2_Pj_valC_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
  ReciprocityTheory.ChartRestriction.G.T0 Filter Topology
variable {D : D7} {T : Top D}
set_option maxHeartbeats 1600000
namespace Formalism.L2.Pj
theorem _root_.solution (h : LawsP T) {j : ℕ} (hj : InR D j) (hG : GenFrEx (T.Q.Xo j) T.Q.c)
    (d : ReciprocityTheory.ChartRestriction.G.T0.Data T.Q.c.F (Comp (T.Q.Xo j) T.Q.c) (fun Z => Om Z) (WTZ D.host.E) (fun Z => AC Z))
    {κ : Comp (T.Q.Xo j) T.Q.c → (T.U j T.σ₀).Comp} (hκ : KappaTie j hG κ) (hd : DTie h j hG d)
    (Z : Comp (T.Q.Xo j) T.Q.c)
    (hbir : ∀ a : Om Z, ∃ (G : WTZ D.host.E) (f p : AC Z), f ∈ (rdData1 h hj hG d hκ hd Z).Rg ∧ p ∈ (rdData1 h hj hG d hκ hd Z).Rg ∧
      f ∈ AG Z G ∧ p ∈ AG Z G ∧ p ≠ 0 ∧ p ∈ Algebra.adjoin T.Q.c.F (Set.range fun i => d.w i Z) ∧
      a = ratio (Ω := Om Z) f p)
    {x : Frame ((T.U j T.σ₀).X (κ Z)).Ψ D.R.r} (hx : x ∈ ((T.U j T.σ₀).X (κ Z)).dom)
    (hgood : ∀ (g : AC Z) (hg : g ∈ (rdData1 h hj hG d hκ hd Z).Rg), g ≠ 0 → ∀ G ∈ (rdData1 h hj hG d hκ hd Z).WE, g ∈ AG Z G → (rdData1 h hj hG d hκ hd Z).rd ⟨g, hg⟩ x ≠ 0) :
    x ∈ genRg (rdData1 h hj hG d hκ hd Z) := by
  have hRd := tieRd1 h hj hG d hκ hd Z
  obtain ⟨uL, W, hev, hwL, hwv, hB1⟩ := id hd
  have hwL0 : ∀ i, d.w i Z ∈ AG Z d.wL := fun i => by rw [hwv i Z, hwL]; exact valC_mem _ _ _ _ _
  have rep : ∀ a : Om Z, ∃ (G : WTZ D.host.E) (f p : AC Z) (_ : f ∈ (rdData1 h hj hG d hκ hd Z).Rg) (_ : p ∈ (rdData1 h hj hG d hκ hd Z).Rg),
      f ∈ AG Z G ∧ p ∈ AG Z G ∧ p ≠ 0 ∧ G ∈ (rdData1 h hj hG d hκ hd Z).WE ∧ a = ratio (Ω := Om Z) f p := by
    intro a
    obtain ⟨G, f, p, hf, hp, hfA, hpA, hp0, hpw, ha⟩ := hbir a
    obtain ⟨r0, hr0⟩ := mem_AG.1 hpA
    have hr : r0 ≠ 0 := fun h0 => hp0 (by rw [hr0, h0, AddMonoidAlgebra.single_zero])
    obtain ⟨m, hm⟩ := adjoin_weight hwL0 hpw G (by rw [hr0]; simpa using hr)
    exact ⟨G, f, p, hf, hp, hfA, hpA, hp0, by rw [hm]; exact (rdData1 h hj hG d hκ hd Z).WE.nsmul_mem (rdData1 h hj hG d hκ hd Z).wL_mem m, ha⟩
  choose Gr fr pr hfr hpr hfAr hpAr hp0r hGEr har using rep
  have sng : ∀ {G : WTZ D.host.E} {q : AC Z}, q ∈ AG Z G → q ≠ 0 → ∃ s : Om Z, q = AddMonoidAlgebra.single G s ∧ s ≠ 0 :=
    fun {G q} hqA hq0 => by
      obtain ⟨s, hs⟩ := mem_AG.1 hqA
      exact ⟨s, hs, fun h0 => hq0 (by rw [hs, h0, AddMonoidAlgebra.single_zero])⟩
  have cons : ∀ (a : Om Z) {G' : WTZ D.host.E} (f' q : AC Z) (hf' : f' ∈ (rdData1 h hj hG d hκ hd Z).Rg) (hq : q ∈ (rdData1 h hj hG d hκ hd Z).Rg),
      f' ∈ AG Z G' → q ∈ AG Z G' → q ≠ 0 → G' ∈ (rdData1 h hj hG d hκ hd Z).WE → a = ratio (Ω := Om Z) f' q →
        (rdData1 h hj hG d hκ hd Z).rd ⟨fr a, hfr a⟩ x / (rdData1 h hj hG d hκ hd Z).rd ⟨pr a, hpr a⟩ x = (rdData1 h hj hG d hκ hd Z).rd ⟨f', hf'⟩ x / (rdData1 h hj hG d hκ hd Z).rd ⟨q, hq⟩ x := by
    intro a G' f' q hf' hq hf'A hqA hq0 hG'E ha'
    have hp1 := hgood _ (hpr a) (hp0r a) _ (hGEr a) (hpAr a)
    have hq1 := hgood _ hq hq0 _ hG'E hqA
    obtain ⟨r1, e1⟩ := mem_AG.1 (hfAr a)
    obtain ⟨r2, e2, hr2⟩ := sng (hpAr a) (hp0r a)
    obtain ⟨r3, e3⟩ := mem_AG.1 hf'A
    obtain ⟨r4, e4, hr4⟩ := sng hqA hq0
    have k1 := har a
    rw [e1, e2, ratio_single _ _ _ hr2] at k1
    rw [e3, e4, ratio_single _ _ _ hr4] at ha'
    have hx' : r1 * r4 = r3 * r2 := (div_eq_div_iff hr2 hr4).1 (k1.symm.trans ha')
    have hcross : fr a * q = f' * pr a := by
      rw [e1, e2, e3, e4, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
        add_comm G' (Gr a), hx']
    have key := congrArg (fun g => (rdData1 h hj hG d hκ hd Z).rd g x)
      (show (⟨fr a, hfr a⟩ * ⟨q, hq⟩ : (rdData1 h hj hG d hκ hd Z).Rg) = ⟨f', hf'⟩ * ⟨pr a, hpr a⟩ from Subtype.ext hcross)
    simp only [map_mul, Pi.mul_apply] at key
    rw [div_eq_div_iff hp1 hq1]
    linear_combination key
  let Pf : Om Z → ℂ := fun a => (rdData1 h hj hG d hκ hd Z).rd ⟨fr a, hfr a⟩ x / (rdData1 h hj hG d hκ hd Z).rd ⟨pr a, hpr a⟩ x
  have hrat1 : ∀ {G : WTZ D.host.E} {q : AC Z}, q ∈ AG Z G → q ≠ 0 → ratio (Ω := Om Z) q q = 1 := by
    intro G q hqA hq0
    obtain ⟨s, rfl, hs⟩ := sng hqA hq0
    rw [ratio_single _ _ _ hs, div_self hs]
  have hrat0 : ∀ {G : WTZ D.host.E} {q : AC Z}, q ∈ AG Z G → q ≠ 0 → ratio (Ω := Om Z) (0 : AC Z) q = 0 := by
    intro G q hqA hq0
    obtain ⟨s, rfl, hs⟩ := sng hqA hq0
    rw [← AddMonoidAlgebra.single_zero G, ratio_single _ _ _ hs, zero_div]
  have hmulE : ∀ a b : Om Z, a * b = ratio (Ω := Om Z) (fr a * fr b) (pr a * pr b) := by
    intro a b
    obtain ⟨r1, e1⟩ := mem_AG.1 (hfAr a)
    obtain ⟨r2, e2, hr2⟩ := sng (hpAr a) (hp0r a)
    obtain ⟨r3, e3⟩ := mem_AG.1 (hfAr b)
    obtain ⟨r4, e4, hr4⟩ := sng (hpAr b) (hp0r b)
    have ka := har a
    have kb := har b
    rw [e1, e2, ratio_single _ _ _ hr2] at ka
    rw [e3, e4, ratio_single _ _ _ hr4] at kb
    rw [e1, e2, e3, e4, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
      ratio_single _ _ _ (mul_ne_zero hr2 hr4), ka, kb, div_mul_div_comm]
  have haddE : ∀ a b : Om Z, a + b = ratio (Ω := Om Z) (fr a * pr b + fr b * pr a) (pr a * pr b) := by
    intro a b
    obtain ⟨r1, e1⟩ := mem_AG.1 (hfAr a)
    obtain ⟨r2, e2, hr2⟩ := sng (hpAr a) (hp0r a)
    obtain ⟨r3, e3⟩ := mem_AG.1 (hfAr b)
    obtain ⟨r4, e4, hr4⟩ := sng (hpAr b) (hp0r b)
    have ka := har a
    have kb := har b
    rw [e1, e2, ratio_single _ _ _ hr2] at ka
    rw [e3, e4, ratio_single _ _ _ hr4] at kb
    rw [e1, e2, e3, e4, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.single_mul_single, add_comm (Gr b) (Gr a), ← AddMonoidAlgebra.single_add,
      ratio_single _ _ _ (mul_ne_zero hr2 hr4), ka, kb, div_add_div _ _ hr2 hr4]
    ring
  have hAGm : ∀ a b : Om Z, pr a * pr b ∈ AG Z (Gr a + Gr b) := fun a b =>
    SetLike.mul_mem_graded (hpAr a) (hpAr b)
  have hne2 : ∀ a b : Om Z, pr a * pr b ≠ 0 := fun a b => mul_ne_zero_AG (hpAr a) (hpAr b) (hp0r a) (hp0r b)
  have hWE2 : ∀ a b : Om Z, Gr a + Gr b ∈ (rdData1 h hj hG d hκ hd Z).WE := fun a b => add_mem (hGEr a) (hGEr b)
  have hpx : ∀ a, (rdData1 h hj hG d hκ hd Z).rd ⟨pr a, hpr a⟩ x ≠ 0 := fun a => hgood _ (hpr a) (hp0r a) _ (hGEr a) (hpAr a)
  let P : Om Z →+* ℂ :=
    { toFun := Pf
      map_one' := by
        show (rdData1 h hj hG d hκ hd Z).rd ⟨fr 1, hfr 1⟩ x / (rdData1 h hj hG d hκ hd Z).rd ⟨pr 1, hpr 1⟩ x = 1
        rw [cons 1 (pr 1) (pr 1) (hpr 1) (hpr 1) (hpAr 1) (hpAr 1) (hp0r 1) (hGEr 1)
          (hrat1 (hpAr 1) (hp0r 1)).symm, div_self (hpx 1)]
      map_mul' := fun a b => by
        show (rdData1 h hj hG d hκ hd Z).rd ⟨fr (a * b), hfr _⟩ x / (rdData1 h hj hG d hκ hd Z).rd ⟨pr (a * b), hpr _⟩ x = Pf a * Pf b
        rw [cons (a * b) (fr a * fr b) (pr a * pr b) (mul_mem (hfr a) (hfr b)) (mul_mem (hpr a) (hpr b))
          (SetLike.mul_mem_graded (hfAr a) (hfAr b)) (hAGm a b) (hne2 a b) (hWE2 a b) (hmulE a b)]
        rw [show (⟨fr a * fr b, mul_mem (hfr a) (hfr b)⟩ : (rdData1 h hj hG d hκ hd Z).Rg) = ⟨fr a, hfr a⟩ * ⟨fr b, hfr b⟩ from rfl,
          show (⟨pr a * pr b, mul_mem (hpr a) (hpr b)⟩ : (rdData1 h hj hG d hκ hd Z).Rg) = ⟨pr a, hpr a⟩ * ⟨pr b, hpr b⟩ from rfl,
          map_mul, map_mul, Pi.mul_apply, Pi.mul_apply, mul_div_mul_comm]
      map_zero' := by
        show (rdData1 h hj hG d hκ hd Z).rd ⟨fr 0, hfr 0⟩ x / (rdData1 h hj hG d hκ hd Z).rd ⟨pr 0, hpr 0⟩ x = 0
        rw [cons 0 0 (pr 0) (zero_mem _) (hpr 0) (zero_mem _) (hpAr 0) (hp0r 0) (hGEr 0)
          (hrat0 (hpAr 0) (hp0r 0)).symm]
        rw [show (⟨0, zero_mem _⟩ : (rdData1 h hj hG d hκ hd Z).Rg) = 0 from rfl, map_zero, Pi.zero_apply, zero_div]
      map_add' := fun a b => by
        show (rdData1 h hj hG d hκ hd Z).rd ⟨fr (a + b), hfr _⟩ x / (rdData1 h hj hG d hκ hd Z).rd ⟨pr (a + b), hpr _⟩ x = Pf a + Pf b
        have hsA : fr a * pr b + fr b * pr a ∈ AG Z (Gr a + Gr b) := by
          refine add_mem (SetLike.mul_mem_graded (hfAr a) (hpAr b)) ?_
          rw [add_comm]; exact SetLike.mul_mem_graded (hfAr b) (hpAr a)
        have hsR : fr a * pr b + fr b * pr a ∈ (rdData1 h hj hG d hκ hd Z).Rg :=
          add_mem (mul_mem (hfr a) (hpr b)) (mul_mem (hfr b) (hpr a))
        rw [cons (a + b) _ (pr a * pr b) hsR (mul_mem (hpr a) (hpr b)) hsA (hAGm a b) (hne2 a b) (hWE2 a b)
          (haddE a b)]
        rw [show (⟨fr a * pr b + fr b * pr a, hsR⟩ : (rdData1 h hj hG d hκ hd Z).Rg) =
            ⟨fr a, hfr a⟩ * ⟨pr b, hpr b⟩ + ⟨fr b, hfr b⟩ * ⟨pr a, hpr a⟩ from rfl,
          show (⟨pr a * pr b, mul_mem (hpr a) (hpr b)⟩ : (rdData1 h hj hG d hκ hd Z).Rg) = ⟨pr a, hpr a⟩ * ⟨pr b, hpr b⟩ from rfl,
          map_add, map_mul, map_mul, map_mul, Pi.add_apply, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply]
        show _ = (rdData1 h hj hG d hκ hd Z).rd ⟨fr a, hfr a⟩ x / (rdData1 h hj hG d hκ hd Z).rd ⟨pr a, hpr a⟩ x + (rdData1 h hj hG d hκ hd Z).rd ⟨fr b, hfr b⟩ x / (rdData1 h hj hG d hκ hd Z).rd ⟨pr b, hpr b⟩ x
        rw [div_add_div _ _ (hpx a) (hpx b)]
        ring }
  have hPf : ∀ a, P a = (rdData1 h hj hG d hκ hd Z).rd ⟨fr a, hfr a⟩ x / (rdData1 h hj hG d hκ hd Z).rd ⟨pr a, hpr a⟩ x := fun a => rfl

  have hwi : ∃ i, (rdData1 h hj hG d hκ hd Z).rd ⟨d.w i Z, (rdData1 h hj hG d hκ hd Z).w_mem i⟩ x ≠ 0 := by
    letI : Field (CAt T.σ₀) := inferInstanceAs (Field ℂ)
    haveI : IsAlgClosed (CAt T.σ₀) := inferInstanceAs (IsAlgClosed ℂ)
    obtain ⟨i, hi⟩ := hB1 (CAt T.σ₀) ((T.U j T.σ₀).un (κ Z) ⟨x, hx⟩)
    refine ⟨i, ?_⟩
    have hm : valC hG (wtA uL) uL.n (W i).1 Z ∈ (rdData1 h hj hG d hκ hd Z).Rg := hRd.2.2.1 uL (W i) hev
    have e1 : (⟨d.w i Z, (rdData1 h hj hG d hκ hd Z).w_mem i⟩ : (rdData1 h hj hG d hκ hd Z).Rg) = ⟨_, hm⟩ := Subtype.ext (hwv i Z)
    rw [e1, hRd.2.2.2.2.1 uL (W i) hm x hx]
    show rdU (T.U j T.σ₀) (W i).1 (κ Z) x ≠ 0
    unfold rdU
    simp only [LinearMap.coe_mk, AddHom.coe_mk, dif_pos hx]
    exact hi
  obtain ⟨i0, hi0⟩ := hwi
  have hPT : P ∈ PT (Ω := Om Z) T.σ₀ := by
    show P.comp (algebraMap T.Q.c.F (Om Z)) = T.σ₀
    ext c
    let Wc : (recB h.toLawsCore).Cusp j uL :=
      (⟨c • (W i0).1, (cutR T.C j uL).smul_mem c (W i0).2⟩ : ↥(cutR T.C j uL))
    show P (algebraMap T.Q.c.F (Om Z) c) = T.σ₀ c
    have hq0m : valC hG (wtA uL) uL.n (W i0).1 Z ∈ (rdData1 h hj hG d hκ hd Z).Rg := hRd.2.2.1 uL (W i0) hev
    have hcm : valC hG (wtA uL) uL.n Wc.1 Z ∈ (rdData1 h hj hG d hκ hd Z).Rg := hRd.2.2.1 uL Wc hev
    have e1 : (⟨d.w i0 Z, (rdData1 h hj hG d hκ hd Z).w_mem i0⟩ : (rdData1 h hj hG d hκ hd Z).Rg) = ⟨_, hq0m⟩ := Subtype.ext (hwv i0 Z)
    have hq0x : (rdData1 h hj hG d hκ hd Z).rd ⟨_, hq0m⟩ x ≠ 0 := by rw [← e1]; exact hi0
    have hev0 : evC hG Z (W i0).1 ≠ 0 := fun h0 => hq0x (by
      rw [show (⟨valC hG (wtA uL) uL.n (W i0).1 Z, hq0m⟩ : (rdData1 h hj hG d hκ hd Z).Rg) = 0 from Subtype.ext (by
        show AddMonoidAlgebra.single _ (evC hG Z (W i0).1) = 0
        rw [h0, AddMonoidAlgebra.single_zero]), map_zero]; rfl)
    have hsm : evC hG Z (Wc : T.R j) =
        algebraMap T.Q.c.F (Om Z) c * evC hG Z (W i0).1 :=
      evalAt_smul (K := T.Q.c.F) (fun S _ _ => FrPt (T.Q.Xo j) T.Q.c S) (fun φ y z => FrMap φ y z) c (W i0).1 _
    have hA0 : valC hG (wtA uL) uL.n (W i0).1 Z ∈ AG Z (wtZ (wtA uL) uL.n) := valC_mem _ _ _ _ _
    have hGE0 : wtZ (wtA uL) uL.n ∈ (rdData1 h hj hG d hκ hd Z).WE := by show Even ((uL.n : ℕ) : ℤ); exact_mod_cast hev
    have hr : algebraMap T.Q.c.F (Om Z) c = ratio (Ω := Om Z) (valC hG (wtA uL) uL.n Wc.1 Z)
        (valC hG (wtA uL) uL.n (W i0).1 Z) := by
      show _ = ratio (Ω := Om Z) (AddMonoidAlgebra.single _ (evC hG Z (Wc : T.R j)))
        (AddMonoidAlgebra.single _ (evC hG Z (W i0).1))
      rw [hsm, ratio_single _ _ _ hev0, mul_div_cancel_right₀ _ hev0]
    have hq0ne : valC hG (wtA uL) uL.n (W i0).1 Z ≠ 0 := fun h0 => hq0x (by
      rw [show (⟨valC hG (wtA uL) uL.n (W i0).1 Z, hq0m⟩ : (rdData1 h hj hG d hκ hd Z).Rg) = 0 from Subtype.ext h0, map_zero]; rfl)
    rw [hPf, cons _ _ _ hcm hq0m (valC_mem _ _ _ _ _) hA0 hq0ne hGE0 hr,
      hRd.2.2.2.2.1 uL Wc hcm x hx, hRd.2.2.2.2.1 uL (W i0) hq0m x hx]
    show rdU (T.U j T.σ₀) (Wc : T.R j) (κ Z) x /
      rdU (T.U j T.σ₀) (W i0).1 (κ Z) x = T.σ₀ c
    have hne0 : rdU (T.U j T.σ₀) (W i0).1 (κ Z) x ≠ 0 := by
      have := hRd.2.2.2.2.1 uL (W i0) hq0m x hx
      rw [this] at hq0x
      exact hq0x
    rw [show (Wc : T.R j) = c • ((W i0 : (recB h.toLawsCore).Cusp j uL) : T.R j)
      from rfl, map_smulₛₗ, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, mul_div_assoc, div_self hne0, mul_one]
  refine ⟨hx, P, hPT, fun G hGE f hf g hg hfA hgA hg0 => ?_⟩
  have hg1 := hgood g hg hg0 G hGE hgA
  rw [hPf, cons (ratio (Ω := Om Z) f g) f g hf hg hfA hgA hg0 hGE rfl, div_mul_cancel₀ _ hg1]
end Formalism.L2.Pj
