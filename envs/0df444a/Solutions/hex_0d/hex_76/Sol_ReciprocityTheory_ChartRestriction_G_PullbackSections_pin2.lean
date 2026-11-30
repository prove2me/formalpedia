-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.pin2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:06:24.896133+00:00
-- url     : https://prove2.me/submissions/e3d541b8-25f6-4306-8458-a94a3224d8d7

import Definitions.hex_91.hex_ce.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_Pin1
import Definitions.hex_4c.hex_f9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_LatticeTraceImaginaryPart
import Theorems.hex_fa.hex_7f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_Pin2_star_real_smul
import Theorems.hex_84.hex_b9.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_Pin2_form_zero
import Theorems.hex_41.hex_26.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_Pin2_hf_add_left
import Theorems.hex_c9.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_Pin2_hf_add_right
import Theorems.hex_ff.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_Pin2_hf_smul_left
import Theorems.hex_f3.hex_e7.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_Pin2_hf_real_smul_right
import Theorems.hex_6b.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_Pin2_hf_re_nonneg
import Theorems.hex_d1.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_Pin2_hm_add_left
import Theorems.hex_11.hex_18.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_Pin2_hm_add_right
import Theorems.hex_fb.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_Pin2_hm_smul_left
import Theorems.hex_a3.hex_8d.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_Pin2_hm_real_smul_right
import Theorems.hex_7f.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_lattice_trace_imaginary_part
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open NumberField ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Complex ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.I2
open scoped ComplexConjugate
attribute [local instance] Classical.propDecidable
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
  {U : Unf Xo c σ r} (hU : IsUnf U) (hσ : GoodEmb c σ) {k : U.Comp} {x : (U.X k).dom}
  (W : UnfAt U k x) (A : ReciprocityTheory.ChartRestriction.G.I2.TorusAt (U.X k) x.1)
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
theorem _root_.solution (hx : (U.X k).IsOrtho x.1) (Wu : UnitAt W) (z z' : Fin W.g → ℂ) :
    Hf (Lmap hU hσ W A z) (Lmap hU hσ W A z') = star (hermForm Wu.Hm (star z) (star z')) := by
  have key : ∀ z z', Hf (Lmap hU hσ W A z) (Lmap hU hσ W A z') -
      (A.sg : ℂ) * star (hermForm Wu.Hm (star z) (star z')) = 0 := by
    intro z z'
    refine Pin2.form_zero (fun z z' => Hf (Lmap hU hσ W A z) (Lmap hU hσ W A z') -
        (A.sg : ℂ) * star (hermForm Wu.Hm (star z) (star z')))
      (Set.range W.Pm) W.per.2.2.2.1 ?_ ?_ ?_ ?_ ?_ z z'
    · intro z z' w
      simp only [map_add, Pin2.hf_add_left, star_add, Pin2.hm_add_left]
      ring
    · intro t z w
      simp only [map_smul, Pin2.hf_smul_left, star_smul, Pin2.hm_smul_left, star_mul', star_star]
      ring
    · intro z w w'
      simp only [map_add, Pin2.hf_add_right, star_add, Pin2.hm_add_right]
      ring
    · intro t z w
      simp only [map_smul, Pin2.hf_real_smul_right, Pin2.star_real_smul, Pin2.hm_real_smul_right, star_mul',
        Complex.star_def, Complex.conj_ofReal]
      ring
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      obtain ⟨h1, h2⟩ := lattice_trace_imaginary_part hU hσ W A hx Wu a b
      show (Hf (Lmap hU hσ W A (star (W.Pm a))) (Lmap hU hσ W A (star (W.Pm b))) -
        (A.sg : ℂ) * star (hermForm Wu.Hm (star (star (W.Pm a))) (star (star (W.Pm b))))).im = 0
      rw [Complex.sub_im, Complex.im_ofReal_mul, h1, h2]
      ring
  rcases A.sg_pm with h | h
  · have := key z z'
    rw [h, Complex.ofReal_one, _root_.one_mul, sub_eq_zero] at this
    exact this
  · rcases Nat.eq_zero_or_pos W.g with hg | hg
    · have hz : ∀ v : Fin W.g → ℂ, v = 0 := fun v => funext fun i => absurd i.2 (by omega)
      rw [hz z, hz z', map_zero]
      simp [Hf, hermForm]
    · exfalso
      obtain ⟨v, hv⟩ : ∃ v : Fin W.g → ℂ, v = Pi.single (⟨0, hg⟩ : Fin W.g) 1 := ⟨_, rfl⟩
      have hv0 : star v ≠ 0 := by
        intro h0
        have := congrFun h0 ⟨0, hg⟩
        simp [hv] at this
      have hpos := Wu.pos (star v) hv0
      have hk := key v v
      rw [h, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, sub_neg_eq_add] at hk
      have hre := congrArg Complex.re hk
      rw [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at hre
      linarith [Pin2.hf_re_nonneg (Lmap hU hσ W A v)]
end ReciprocityTheory.ChartRestriction.G.PullbackSections
