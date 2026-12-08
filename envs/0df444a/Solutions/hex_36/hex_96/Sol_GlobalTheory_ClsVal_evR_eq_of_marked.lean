-- Prove2me | solution 1 for GlobalTheory.ClsVal.evR_eq_of_marked
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T00:01:43.543786+00:00
-- url     : https://prove2.me/submissions/581bd3f9-2f45-4ddb-868e-317b581a3bf2

import Mathlib
import Definitions.hex_02.hex_09.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_DatEqZero
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_78.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSymplecticCoordinatesOfIsPeriod
import Definitions.hex_57.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianFormAtFrameLaws
import Definitions.hex_05.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ConstOfNormFactorUnitFr
import Definitions.hex_fe.hex_73.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ComponentEqOfMatchedLatticesMarkings
import Definitions.hex_2c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsTestRingInjective
import Definitions.hex_82.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongrOfDvdModulus
import Definitions.hex_a3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsUnf
import Definitions.hex_78.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsHermCoordOfDatum
import Definitions.hex_e3.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_InjectiveOfKerCountable
import Theorems.hex_e8.hex_33.Thm_GlobalTheory_ClsVal_exists_isometry
import Theorems.hex_14.hex_3f.Thm_GlobalTheory_ClsVal_exists_const
import Theorems.hex_0a.hex_5e.Thm_Formalism_FrobeniusOrbits_Final_cmType
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_07.hex_9f.Thm_GlobalTheory_Dict_UW_ik_injective
import Theorems.hex_6e.hex_86.Thm_GlobalTheory_Dict_index_eq_of_marked_isometry
import Theorems.hex_c7.hex_e9.Thm_GlobalTheory_Dict_nonempty_uw
import Theorems.hex_d9.hex_67.Thm_GlobalTheory_FamIntAt_exists_const
import Theorems.hex_3a.hex_23.Thm_GlobalTheory_FramePeriod_cmType
import Theorems.hex_fd.hex_99.Thm_GlobalTheory_FrameUnif_exists_unf_hasPrinc
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_ea.hex_bb.Thm_GlobalTheory_IsUnfEx_exists_xi
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_23.hex_ce.Thm_GlobalTheory_Relab_relab_good
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_c5.hex_bc.Thm_GlobalTheory_SymLiftOdd_exists_const
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_73.hex_6f.Thm_GlobalTheory_UnifPoint_exists_isometry
import Theorems.hex_c8.hex_57.Thm_GlobalTheory_exists_herm_coord_of_datum
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_fd.hex_72.Thm_ReciprocityTheory_ChartRestriction_G_H1_exists_const
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj GlobalTheory.Dict GlobalTheory.ClsVal
open scoped Classical
open GlobalTheory GlobalTheory.ClsVal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.ClsVal
theorem _root_.solution (σ : c.F →+* ℂ) (hσ : GoodEmb c σ) (hA : l.A = 1) {f : Rul Xo c} (hf : f ∈ sec Xo c 0 0)
    (h1 : ∀ y : FrPt Xo c (CAt σ), ‖Formalism.L2.PjFree.toC (evR Xo c f y)‖ = 1) {r g : ℕ} {X : Data E r}
    {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} {idx : Fin g ≃ X.Ψ × Fin r} {e : Fin g ≃ Lt1 Dw} {L : Lt E r} (hr : 1 ≤ r)
    (hs : IsSympl X bas) {mk : Dw.La →ₗ[𝓞 E] (Fin r → E)} (hm : ∀ a, mk a ∈ L) :
    letI : Algebra c.F ℂ := σ.toAlgebra
    ∀ x ∈ X.dom, ∀ x' ∈ X.dom, ∀ (y y' : FrPt Xo c ℂ) (A : AnFib X bas idx e x L y) (A' : AnFib X bas idx e x' L y'),
      A.Marked mk → A'.Marked mk → evR Xo c f y = evR Xo c f y' := by
  letI : Algebra c.F ℂ := σ.toAlgebra
  intro x hx x' hx' y y' A A' hk hk'
  have hD : 1 ≤ Dw.p + Dw.q := by
    obtain ⟨τ⟩ : Nonempty (E →+* ℂ) := inferInstance
    obtain ⟨τ'⟩ : Nonempty X.Ψ := by
      by_cases h : τ ∈ X.Ψ
      · exact ⟨⟨τ, h⟩⟩
      · exact ⟨⟨_, not_not.1 (mt (X.cmType τ).2 h)⟩⟩
    obtain ⟨ρ, i⟩ := e (idx.symm (τ', ⟨0, hr⟩))
    have := i.pos
    unfold Datum.mult at this
    split_ifs at this <;> omega
  obtain ⟨ξ₀, hcc, hne, him⟩ := GlobalTheory.IsUnfEx.exists_xi H
  have hcc' : FD.cc (-ξ₀) = -(-ξ₀) := by
    unfold FD.cc at hcc ⊢
    rw [map_neg, hcc]
  obtain ⟨Gm, φ, hφ⟩ :=
    GlobalTheory.exists_herm_coord_of_datum E H Dw (-ξ₀) hcc' (neg_ne_zero.2 hne) (Dw.p + Dw.q) rfl
  obtain ⟨U, hU, -⟩ := GlobalTheory.FrameUnif.exists_unf_hasPrinc E H Dw l Xo c σ (Dw.p + Dw.q) ξ₀ Gm φ hD hσ hcc him hφ
  obtain ⟨W⟩ := nonempty_uw hU
  obtain ⟨C, hC⟩ := exists_const hU W hf h1
  obtain ⟨k, P, hP, hy, hv⟩ := hC y
  obtain ⟨k', P', hP', hy', hv'⟩ := hC y'
  have hg : g = W.g := Fin.equiv_iff_eq.1 ⟨e.trans W.e.symm⟩
  obtain ⟨ga, hE, hM⟩ := exists_isometry A hs hx hg W.F _ hP hy
  obtain ⟨ga', hE', hM'⟩ := exists_isometry A' hs hx' hg W.F _ hP' hy'
  obtain rfl : k = k' := by
    refine W.ik_injective hσ hU hD (index_eq_of_marked_isometry W.F hD hσ
      ((GlobalTheory.Relab.relab_good E H l c σ hσ).2.2.2 Dw W.g W.e) _ _ (ga.symm.trans ga') (fun a b => ?_) (fun a ha => ?_)
      fun a => ⟨ga' (ga.symm (W.F.t _ a)) - W.F.t _ a, by rw [hA, one_smul, add_sub_cancel]; rfl⟩)
    · have h := hE (ga.symm a) (ga.symm b)
      rw [ga.apply_symm_apply, ga.apply_symm_apply, ← hE'] at h
      exact_mod_cast h.symm
    · obtain ⟨u, hu⟩ := hM mk hm hk a ha
      obtain ⟨u', hu'⟩ := hM' mk hm hk' a ha
      refine ⟨u' - ga' (ga.symm u), ?_⟩
      rw [eq_sub_of_add_eq hu.symm, map_sub, map_nsmul, LinearEquiv.trans_apply, ga.symm_apply_apply, hu', smul_sub,
        add_sub_assoc]
      rfl
  exact hv.trans hv'.symm
end GlobalTheory.ClsVal
