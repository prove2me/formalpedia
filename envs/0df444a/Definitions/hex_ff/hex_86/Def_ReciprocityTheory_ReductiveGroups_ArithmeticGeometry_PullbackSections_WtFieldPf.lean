-- Prove2me | Definitions.hex_ff.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_WtFieldPf
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_WtFieldPf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T15:43:33.306597+00:00
-- url     : https://prove2.me/theorems/ff86c5c1-93c6-5e8d-b410-10fbb5adb0a0
-- title:
--   Wt Field Pf
-- statement:
--   Definitions and structural lemmas for Wt Field Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/WtFieldPf.lean

import Definitions.hex_d7.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_WtFieldPfA
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e4.hex_ba.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_wtfA_comb_change
import Theorems.hex_c3.hex_24.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_wtfA_comb_eig
import Theorems.hex_1f.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_wtfA_comb_tan
import Theorems.hex_54.hex_dc.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_wtfA_isComb_iff
import Theorems.hex_25.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_wtfA_scal_mul
import Theorems.hex_a3.hex_d4.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_wtfA_scal_res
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
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
section Bor
variable {R : Type} [CommRing R] [Algebra c.F R]
def wtf_sec (z : FrPt Xo c R) (a : R) : LB.Sec (PPx z.x) where
  f i := scal z.x a i * z.s.f i
  compat i j := by
    rw [map_mul, map_mul, z.s.compat i j, wtfA_scal_res]
    ring
def wtf_borPt (hA : TanAddSt Xo) (z : FrPt Xo c R) (t₀ : Ix Dw → Rˣ)
    (M : ∀ τ : E →+* ℂ, Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) R)
    (hd : ∀ τ i, M τ i i = t₀ (some ⟨τ, i⟩)) (hlow : ∀ τ i j, i < j → M τ i j = 0) : FrPt Xo c R where
  x := z.x
  x_over := z.x_over
  u τ i := (wtfA_comb z.x (fun j => wtfA_lt z.x (z.u τ j) (z.tan τ j)) (M τ i)).left
  tan τ i := wtfA_comb_tan z.x _ (fun j => z.tan τ j) _
  eig τ i := wtfA_comb_eig (c := c) z.x τ _ (fun j => z.eig τ j) _
  basis τ w hw he := by
    have hV : ∀ j, IsTanAt z.x (wtfA_lt z.x (z.u τ j) (z.tan τ j)).left := z.tan τ
    have ht' : ∀ i, IsTanAt z.x (wtfA_comb z.x (fun j => wtfA_lt z.x (z.u τ j) (z.tan τ j)) (M τ i)).left :=
      fun i => wtfA_comb_tan z.x _ hV _
    have hlt : ∀ i, wtfA_lt z.x _ (ht' i) = wtfA_comb z.x (fun j => wtfA_lt z.x (z.u τ j) (z.tan τ j)) (M τ i) :=
      fun i => Over.OverMorphism.ext rfl
    have hiff : ∀ a, IsCombAt z.x (fun i => (wtfA_comb z.x (fun j => wtfA_lt z.x (z.u τ j) (z.tan τ j))
        (M τ i)).left) a w ↔ IsCombAt z.x (z.u τ) (Matrix.vecMul a (M τ)) w := by
      intro a
      rw [wtfA_isComb_iff z.x _ ht', wtfA_isComb_iff z.x _ (z.tan τ)]
      simp only [hlt]
      rw [wtfA_comb_change z.x hA _ hV]
    obtain ⟨b, hb, hbu⟩ := z.basis τ w hw he
    have hdet : IsUnit (M τ).det := by
      rw [Matrix.det_of_isLowerTriangular (M τ) (fun i j hij => hlow τ i j hij), IsUnit.prod_univ_iff]
      intro i
      rw [hd]
      exact Units.isUnit _
    refine ⟨Matrix.vecMul b (M τ)⁻¹, (hiff _).2 ?_, fun a ha => ?_⟩
    · rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hdet, Matrix.vecMul_one]
      exact hb
    · have e := hbu _ ((hiff a).1 ha)
      rw [← e, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet, Matrix.vecMul_one]
  s := wtf_sec z (t₀ none)
  gen s' := by
    obtain ⟨b, hb, hbu⟩ := z.gen s'
    refine ⟨b * ((t₀ none)⁻¹ : Rˣ), fun i => ?_, fun a ha => ?_⟩
    · show s'.f i = scal z.x _ i * (scal z.x (t₀ none : R) i * z.s.f i)
      rw [← _root_.mul_assoc, wtfA_scal_mul, _root_.mul_assoc, Units.inv_mul, _root_.mul_one]
      exact hb i
    · have h2 : a * (t₀ none : R) = b := hbu _ fun i => by
        rw [ha i]
        show scal z.x a i * (scal z.x (t₀ none : R) i * z.s.f i) = _
        rw [← _root_.mul_assoc, wtfA_scal_mul]
      rw [← h2, _root_.mul_assoc, Units.mul_inv, _root_.mul_one]
end Bor
end ReciprocityTheory.ChartRestriction.G.PullbackSections


