-- Prove2me | solution 1 for GlobalTheory.ClsVal.Reach.comp_eq_of_marked
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:24:27.287368+00:00
-- url     : https://prove2.me/submissions/44370d7a-48ff-44ed-b38e-1c42bae83994

import Mathlib
import Definitions.hex_02.hex_09.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_DatEqZero
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
import Definitions.hex_db.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalSchwartzBruhatAlgebraIntegralLinear
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_2a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaSeriesTestFunctionHolomorphicWeight
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_05.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ConstOfNormFactorUnitFr
import Definitions.hex_ba.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FgOfSmulLe
import Definitions.hex_ef.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FramedPointGeneratorIsThetaLevelOne
import Definitions.hex_6d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSymplOfSelfDual
import Definitions.hex_1e.hex_02.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AnalyticFibreUnitFrameUniformisation
import Definitions.hex_8d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_UniformisationComponentLatticesMarkings
import Definitions.hex_f0.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProdLevelOneThetaEqVacuumTheta
import Definitions.hex_e2.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsLiftMarked
import Definitions.hex_e3.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_InjectiveOfKerCountable
import Definitions.hex_74.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricLiftsOfFrames
import Definitions.hex_0c.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ClassSumEvalComplexPointEqClassicalStatement
import Definitions.hex_14.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RdUEqConstMulClsSum
import Theorems.hex_2c.hex_fc.Thm_GlobalTheory_ClsVal_Reach_re_eq_zero_of_sq
import Theorems.hex_14.hex_3f.Thm_GlobalTheory_ClsVal_exists_const
import Theorems.hex_e8.hex_33.Thm_GlobalTheory_ClsVal_exists_isometry
import Theorems.hex_7f.hex_9d.Thm_GlobalTheory_Dict_MarkLift_emb_ext
import Theorems.hex_07.hex_9f.Thm_GlobalTheory_Dict_UW_ik_injective
import Theorems.hex_6e.hex_86.Thm_GlobalTheory_Dict_index_eq_of_marked_isometry
import Theorems.hex_c7.hex_e9.Thm_GlobalTheory_Dict_nonempty_uw
import Theorems.hex_fd.hex_99.Thm_GlobalTheory_FrameUnif_exists_unf_hasPrinc
import Theorems.hex_ea.hex_bb.Thm_GlobalTheory_IsUnfEx_exists_xi
import Theorems.hex_fb.hex_d2.Thm_GlobalTheory_LevelCoverCompare_evR_fnRule
import Theorems.hex_11.hex_a6.Thm_GlobalTheory_LevelCoverCompare_fnAt_comp
import Theorems.hex_04.hex_68.Thm_GlobalTheory_LevelCoverCompare_fnRule_mem
import Theorems.hex_02.hex_85.Thm_GlobalTheory_LevelFibre_exists_spMap
import Theorems.hex_23.hex_ce.Thm_GlobalTheory_Relab_relab_good
import Theorems.hex_c8.hex_57.Thm_GlobalTheory_exists_herm_coord_of_datum
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open AlgebraicGeometry CategoryTheory NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj GlobalTheory.Dict GlobalTheory.ClsVal
open scoped Classical
namespace GlobalTheory.ClsVal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
theorem evR_eq_of_marked (σ : c.F →+* ℂ) (hσ : GoodEmb c σ) (hA : l.A = 1) {f : Rul Xo c} (hf : f ∈ sec Xo c 0 0)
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
end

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
open GlobalTheory GlobalTheory.ClsVal GlobalTheory.ClsVal.Reach
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.IndefiniteRowSideFullHecke.DeltaDatumCombinedCoefficient (fnAt basePt)
open GlobalTheory.LevelCoverCompare (fnRule evR_fnRule fnRule_mem fnAt_comp)
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l l₂ : Geo.Tor.Level H}
theorem solution {Xo : Moduli Dw l₂} {c : Coeff l₂} [inst : Algebra c.F ℂ] (hσ : GoodEmb c (algebraMap c.F ℂ))
    (hA : l.A = 1) (hA₂ : l₂.A = 1) (t : Xo.X ⟶ Sp (KA l)) {r g : ℕ} {X : Data E r}
    {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} {idx : Fin g ≃ X.Ψ × Fin r} {e : Fin g ≃ Lt1 Dw} {L : Lt E r} (hr : 1 ≤ r)
    (hs : IsSympl X bas) {mk : Dw.La →ₗ[𝓞 E] (Fin r → E)} (hm : ∀ a, mk a ∈ L) {x x' : Frame X.Ψ r} (hx : x ∈ X.dom)
    (hx' : x' ∈ X.dom) {y y' : FrPt Xo c ℂ} (A : AnFib X bas idx e x L y) (A' : AnFib X bas idx e x' L y')
    (hk : A.Marked mk) (hk' : A'.Marked mk) : y.x ≫ t = y'.x ≫ t := by
  obtain ⟨σ, rfl⟩ : ∃ σ : c.F →+* ℂ, inst = σ.toAlgebra := ⟨algebraMap c.F ℂ, Algebra.algebra_ext _ _ fun _ => rfl⟩
  letI : Algebra c.F ℂ := σ.toAlgebra
  let ρ : KA l := (baseKA l).ρ
  let u : KA l := (1 + ρ) / (1 - ρ)
  let g₀ : Γ(Xo.XF c, ⊤) := (pullback.fst _ _ ≫ t : Xo.XF c ⟶ Sp (KA l)).appTop.hom (toΓ (KA l) u)
  have hre : ∀ β : KA l →+* ℂ, (β ρ).re = 0 := fun β =>
    re_eq_zero_of_sq H.d_prime.pos (by rw [← map_pow, (baseKA l).ρ_sq]; simp)
  have hne : ∀ β : KA l →+* ℂ, 1 - β ρ ≠ 0 := fun β h => by
    have := congrArg Complex.re h
    simp [hre β] at this
  have hval : ∀ (z : FrPt Xo c ℂ) (β : KA l →+* ℂ), z.x ≫ t = Geo.Tor.spMap β →
      evR Xo c (fnRule g₀) z = (1 + β ρ) / (1 - β ρ) := fun z β hβ => by
    have h1 : fnAt (basePt z) g₀ = fnAt (basePt z ≫ pullback.fst _ _ ≫ t) (toΓ (KA l) u) := rfl
    have h2 : fnAt (𝟙 (Sp (KA l))) (toΓ (KA l) u) = u := by
      simp [fnAt, toΓ]
    rw [evR_fnRule, h1, basePt, pullback.lift_fst_assoc, hβ, ← Category.comp_id (Geo.Tor.spMap β), fnAt_comp, h2]
    simp [u]
  have h1 : ∀ z : FrPt Xo c (CAt σ), ‖Formalism.L2.PjFree.toC (evR Xo c (fnRule g₀) z)‖ = 1 := fun z => by
    obtain ⟨β, hβ⟩ := LevelFibre.exists_spMap (A := KA l) (B := ℂ) (z.x ≫ t)
    refine (congrArg norm (hval z β hβ)).trans ?_
    rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 (hne β)), Complex.norm_def, Complex.norm_def]
    simp [Complex.normSq_apply, hre β]
  obtain ⟨β, hβ⟩ := LevelFibre.exists_spMap (y.x ≫ t)
  obtain ⟨β', hβ'⟩ := LevelFibre.exists_spMap (y'.x ≫ t)
  have h := evR_eq_of_marked σ hσ hA₂ (fnRule_mem g₀) h1 hr hs hm x hx x' hx' y y' A A' hk hk'
  rw [hval y β hβ, hval y' β' hβ', div_eq_div_iff (hne β) (hne β')] at h
  rw [hβ, hβ', MarkLift.emb_ext hA (β := β) (β' := β') (by linear_combination (1 / 2 : ℂ) * h)]
