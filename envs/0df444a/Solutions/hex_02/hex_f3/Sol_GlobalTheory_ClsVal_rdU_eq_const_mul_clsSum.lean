-- Prove2me | solution 1 for GlobalTheory.ClsVal.rdU_eq_const_mul_clsSum
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:55:31.214843+00:00
-- url     : https://prove2.me/submissions/18541196-6f39-4701-888f-0c4052e3da33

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
import Theorems.hex_ef.hex_b1.Thm_GlobalTheory_ClsVal_Const_isSB_gphi
import Theorems.hex_76.hex_89.Thm_GlobalTheory_ClsVal_Reach_exists_lift_of_reached
import Theorems.hex_b3.hex_47.Thm_GlobalTheory_Dict_GenLatCmp_genLat_vset
import Theorems.hex_7b.hex_e1.Thm_GlobalTheory_Dict_MarkLift_exists_lift_marked
import Theorems.hex_6f.hex_cf.Thm_GlobalTheory_Dict_VacNorm_norm_factor_eq
import Theorems.hex_9e.hex_10.Thm_GlobalTheory_Dict_VacProd_prod_eq_mul_thA
import Theorems.hex_23.hex_7f.Thm_GlobalTheory_Dict_bchar_ne_zero_of_mem_bor
import Theorems.hex_fc.hex_58.Thm_GlobalTheory_Dict_const_of_norm_factor_unitFr
import Theorems.hex_3c.hex_b5.Thm_GlobalTheory_Dict_exists_unitFr_rmul
import Theorems.hex_52.hex_17.Thm_GlobalTheory_Dict_isTheta1_of_reads_generator
import Theorems.hex_cb.hex_16.Thm_GlobalTheory_Dict_uw_anFib
import Theorems.hex_a7.hex_c4.Thm_GlobalTheory_Dict_uw_lattice
import Theorems.hex_db.hex_24.Thm_GlobalTheory_SW_theta_holomorphic_weight
import Theorems.hex_9c.hex_a7.Thm_GlobalTheory_T_classSum_eval_complex_point_eq_classical
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_CVA_cmHostUnit_add_conj_eq_one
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
namespace GlobalTheory.ClsVal.Const
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ}
theorem exists_const (X : Data E r) (la : Wt X.Ψ r) (ρ : ℝ) (hρ : 0 < ρ)
    (κ : ∀ x ∈ X.dom, IsUnitFr X x → ℂ) (hκ : ∀ x hx hu, ‖κ x hx hu‖ = ρ) :
    ∃ C : ℂ, ‖C‖ = ρ ∧ ∀ R T : Frame X.Ψ r → ℂ, DifferentiableOn ℂ R X.dom → DifferentiableOn ℂ T X.dom →
      (∀ x ∈ X.dom, ∀ b ∈ Bor X.Ψ r, R (rmul x b) = bchar la b * R x ∧ T (rmul x b) = bchar la b * T x) →
      (∀ x hx hu, R x = κ x hx hu * T x) → ∀ x ∈ X.dom, R x = C * T x := by
  obtain ⟨C, -, hC⟩ := const_of_norm_factor_unitFr E r X la
    {q : (Frame X.Ψ r → ℂ) × (Frame X.Ψ r → ℂ) // DifferentiableOn ℂ q.1 X.dom ∧ DifferentiableOn ℂ q.2 X.dom ∧
      (∀ x ∈ X.dom, ∀ b ∈ Bor X.Ψ r, q.1 (rmul x b) = bchar la b * q.1 x ∧ q.2 (rmul x b) = bchar la b * q.2 x) ∧
      ∀ x hx hu, q.1 x = κ x hx hu * q.2 x} (fun q => q.1.1) (fun q => q.1.2) ρ hρ
    (fun q => ⟨q.2.1, q.2.2.1, q.2.2.2.1⟩) (fun x hx hu => ⟨κ x hx hu, hκ x hx hu, fun q => q.2.2.2.2 x hx hu⟩)
  by_cases h : ‖C‖ = ρ
  · exact ⟨C, h, fun R T h1 h2 h3 h4 => hC ⟨⟨R, T⟩, h1, h2, h3, h4⟩⟩
  refine ⟨ρ, by simp [hρ.le], fun R T h1 h2 h3 h4 x hx => ?_⟩
  have h5 : ∀ y ∈ X.dom, R y = C * T y := hC ⟨⟨R, T⟩, h1, h2, h3, h4⟩
  obtain ⟨b, hb, hxb, hu⟩ := exists_unitFr_rmul X hx
  have h6 : T (rmul x b) = 0 := by
    by_contra h0
    exact h (by rw [mul_right_cancel₀ h0 ((h5 _ hxb).symm.trans (h4 _ hxb hu)), hκ])
  rw [(h3 x hx b hb).2, mul_eq_zero, or_iff_right (bchar_ne_zero_of_mem_bor la hb)] at h6
  rw [h5 x hx, h6, mul_zero, mul_zero]
end GlobalTheory.ClsVal.Const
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
open GlobalTheory.ClsVal.Const
theorem solution : Formalism.MainNotions.ModuliIntegralCharts.H1.ChartIndepSt2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l) (σ : c.F →+* ℂ) (r : ℕ) (U : Formalism.L2.PjFree.Unf Xo c σ r), GoodEmb c σ → Formalism.L2.PjFree.IsUnf U → 1 ≤ r → l.A = 1 → ∀ (W : UW U) (k : U.Comp) (n : ℕ) (a : (E →+* ℂ) × ℕ → ℕ), Dom a n → ∀ (Dc : Dic Dw c σ (U.X k) W.g Dw.p n a), Dc.e = W.e → ∀ v : TF n W.g, IsVac (U.X k) Dc.bas (H.w0 : E) (tens (stdL E n) (U.X k).Λ) v → ∃ C : ℂ, (∀ x ∈ (U.X k).dom, IsUnitFr (U.X k) x → ∀ (θ : (Fin W.g → ℂ) → ℂ) (κ : ℂ), IsTheta1 (U.X k) Dc.bas Dc.idx (H.w0 : E) x (U.X k).Λ θ → MeanOne (U.X k) Dc.bas Dc.idx x (U.X k).Λ θ → (∀ z : Fin n → Fin W.g → ℂ, ∏ b, θ (z b) = κ * thA (U.X k) Dc.bas Dc.idx v x z) → ‖κ‖ = ‖C‖) ∧ C ≠ 0 ∧ ∀ (d : DeltaDat Xo c n) [Algebra d.c₂.F ℂ], (∀ t : c.F, algebraMap d.c₂.F ℂ (d.eF t) = σ t) → d.IsLev → d.l₂.A = 1 → (∃ _ : StarRing (𝓞 E), IsNab d.Xo₂ d.c₂ d.nab₂) → ∀ cv : (Dw.La →ₗ[𝓞 E] (Fin r → E)) → ℂ, (∀ mk, ‖cv mk‖ = 1) → CvIs d (U.X k) Dc.bas Dc.idx W.e (U.X k).Λ cv → ∀ mk₂ : Dw.La →ₗ[𝓞 E] (Fin r → E), IsMark d.l₂ (U.X k).Λ mk₂ → MarkOver l d.l₂ (U.X k).Λ (W.mark k) mk₂ → (Dw.p = Dw.q → (∀ h : KA l ≤ KA d.l₂, d.r ≫ Xo.s = d.Xo₂.s ≫ Geo.Tor.spMap (IntermediateField.inclusion h).toRingHom) ∨ ∃ (x₀ : (U.X k).dom) (y₂ : FrPt d.Xo₂ d.c₂ ℂ) (A₂ : AnFib (U.X k) Dc.bas Dc.idx W.e x₀ (U.X k).Λ y₂), (letI : Algebra c.F ℂ := σ.toAlgebra; FrOver d y₂ (unC U k x₀)) ∧ A₂.Marked mk₂) → ∀ (Cl : Type) [Fintype Cl] (w : Cl → (Fin n → LevQ Dw d.l₂) → c.F) (La : Cl → GenLat E n) (Nc gam : Cl → ℕ) (vol : c.F) (ep : Cl → c.F) (Vs : Type) [AddCommGroup Vs] [Module c.F Vs] (io : Vs →ₗ[c.F] MvPolynomial (LtN Dw n) c.F) (xs : Cl → Vs), LatsOK d.l₂.M La Nc → (∀ j, io (xs j) ∈ HHa Dw.mult n c.F ComplexEmbedding.conjugate (InPsi H) (fun τ i => a (τ, i))) → ∀ Y : Cl → (Fin n → LevQ Dw d.l₂) → Matrix (Fin n) (Fin r) E, (∀ j, IsRoots d.l₂ (U.X k).Λ mk₂ (Nc j) (Y j)) → ∀ f ∈ sec Xo c a n, IsThClsD Xo c d w La Nc gam vol ep io xs f → ∀ x ∈ (U.X k).dom, Formalism.L2.PjFree.rdU U f k x = C * cv mk₂ * clsSum σ (U.X k) Dc.hr Dc.bas Dc.idx Dc.eL w La Nc gam vol ep (fun j => io (xs j)) (U.X k).Λ v Y x := by
  intro hCI E _ _ _ H Dw l Xo c σ r U hσ hU hr1 hA1 W k n a hdom Dc hDe v hv
  letI : Algebra c.F ℂ := σ.toAlgebra
  have hn : Even n := hdom.2
  obtain ⟨-, hL, hmk, -⟩ := uw_lattice E H Dw l Xo c σ r U hσ hU hr1 W k
  have hw : IsIntegral ℤ (H.w0 : E) := H.w0.isIntegral_coe
  have hw' : (H.w0 : E) + cc (H.w0 : E) = 1 := by
    rw [cc, ← H.bar_eq]
    exact_mod_cast congrArg (fun t : 𝓞 E => (t : E)) (PullbackSections.CVA.cmHostUnit_add_conj_eq_one H)
  obtain ⟨ρ, hρ, hnorm⟩ := VacNorm.norm_factor_eq E r _ _ Dc.bas Dc.idx n Dc.sympl hn _ hw hw' _ hL v hv
  have hpt : ∀ x (hx : x ∈ (U.X k).dom), IsUnitFr (U.X k) x → ∃ κ : ℂ, ‖κ‖ = ρ ∧
      ∃ (A : AnFib (U.X k) Dc.bas Dc.idx W.e x (U.X k).Λ (unC U k ⟨x, hx⟩)) (θ : (Fin W.g → ℂ) → ℂ),
        A.Marked (W.mark k) ∧ A.Reads 1 (unC U k ⟨x, hx⟩).s θ ∧
        ∀ z : Fin n → Fin W.g → ℂ, ∏ b, θ (z b) = κ * thA (U.X k) Dc.bas Dc.idx v x z := by
    intro x hx hux
    obtain ⟨A, hA, θ, hθ, hmean⟩ := uw_anFib E H Dw l Xo c σ r U hσ hU hr1 W k Dc.bas Dc.idx Dc.sympl
      (hDe ▸ Dc.per_eq) (hDe ▸ Dc.ty_eq) ⟨x, hx⟩ hux
    have hT := isTheta1_of_reads_generator E H Dw l Xo c r _ _ Dc.bas Dc.idx W.e x _ _ A Dc.sympl hx hL θ hθ
    obtain ⟨κ, hκ⟩ := VacProd.prod_eq_mul_thA E r _ _ Dc.bas Dc.idx n Dc.sympl hn _ hw hw' _ hL v hv x hx θ hT
    exact ⟨κ, hnorm x hx hux θ κ hT hmean hκ, A, θ, hA, hθ, hκ⟩
  choose κ hκ hpt using hpt
  obtain ⟨C, hC, hCe⟩ := Const.exists_const (U.X k) (Formalism.L2.PjFree.laU U a n k) ρ hρ κ hκ
  refine ⟨C, fun x hx hu θ κ' h1 h2 h3 => (hnorm x hx hu θ κ' h1 h2 h3).trans hC.symm,
    norm_pos_iff.1 (hC ▸ hρ), ?_⟩
  intro d _ halg hlev hA2 hnab cv _ hcv mk₂ hmk₂ hover hK Cl _ w La Nc gam vol ep Vs _ _ io xs hlat hP Y hY f hf hcls
    x hx
  have hM : 0 < d.l₂.M := lt_of_lt_of_le (by norm_num) d.l₂.three_le
  have hth := fun j => theta_holomorphic_weight E r _ _ _ Dc.hr Dc.bas Dc.idx n Dc.sympl hn _ _ _
    (isSB_gphi Dc.idx Dc.sympl hn hw hw' hL
      ((GenLatCmp.genLat_vset E n (La j).La).2.1 _ (Nc j) hM (hlat j).1 (hlat j).2.1 (hlat j).2.2) hv.1
      (fun q => σ (w j q)) (Y j)) _ (Dc.mem _ (hP j))
  rw [Dc.wt_eq] at hth
  have hsec := hU.2.2.2.2.1 a n hdom f hf k
  rw [_root_.mul_assoc]
  refine hCe (Formalism.L2.PjFree.rdU U f k) (fun x => cv mk₂ * clsSum σ (U.X k) Dc.hr Dc.bas Dc.idx Dc.eL w La Nc gam vol ep
    (fun j => io (xs j)) (U.X k).Λ v Y x) hsec.1 ?_ (fun x hx b hb => ⟨hsec.2.1 x hx b hb, ?_⟩) ?_ x hx
  · exact (DifferentiableOn.fun_sum fun j _ => (hth j).1.const_mul _).const_mul _
  · simp only [clsSum]
    rw [mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hth j).2.1 x hx b hb, mul_left_comm]
    rfl
  · intro x hx hux
    obtain ⟨A, θ, hA, hθ, hprod⟩ := hpt x hx hux
    obtain ⟨y₂, A₂, hy₂, hA₂, hrd⟩ : ∃ (y₂ : FrPt d.Xo₂ d.c₂ ℂ) (A₂ : AnFib (U.X k) Dc.bas Dc.idx W.e x (U.X k).Λ y₂),
        FrOver d y₂ (unC U k ⟨x, hx⟩) ∧ A₂.Marked mk₂ ∧
          ∀ θ, A.Reads 1 (unC U k ⟨x, hx⟩).s θ → A₂.Reads 1 y₂.s θ := by
      by_cases hK' : Dw.p = Dw.q → ∀ h : KA l ≤ KA d.l₂,
          d.r ≫ Xo.s = d.Xo₂.s ≫ Geo.Tor.spMap (IntermediateField.inclusion h).toRingHom
      · exact MarkLift.exists_lift_marked E H Dw l Xo c n d halg hlev hA1 hA2 hK' r _ _ Dc.bas Dc.idx W.e x _ _ A
          Dc.sympl hx hL _ mk₂ hmk hA hmk₂ hover
      · obtain ⟨hpq, hK''⟩ := Classical.not_imp.1 hK'
        obtain ⟨x₀, z₀, A₀, h₀, hA₀⟩ := (hK hpq).resolve_left hK''
        have hσ₂ : GoodEmb d.c₂ (algebraMap d.c₂.F ℂ) := by
          have h1 : d.eF (IntermediateField.inclusion c.le (baseKA l).ρ) =
              IntermediateField.inclusion d.c₂.le (baseKA d.l₂).ρ := Subtype.ext rfl
          change algebraMap d.c₂.F ℂ (IntermediateField.inclusion d.c₂.le (baseKA d.l₂).ρ) = _
          rw [← h1, halg]
          exact hσ
        exact Reach.exists_lift_of_reached d halg hσ₂ hlev hA1 hA2 hr1 A Dc.sympl hx hL hmk hA hmk₂ hover x₀.2 A₀ h₀ hA₀
    have hval := GlobalTheory.T.classSum_eval_complex_point_eq_classical hCI E H Dw l Xo c n d halg hnab r _ _ Dc.bas Dc.idx W.e x _ _ y₂ A₂ hy₂ Dc.sympl hx hL
      _ Dc.hr Dc.eL hU.1 hn (hDe ▸ Dc.dir_eq) θ v _ (hrd θ hθ) hv hprod mk₂ hmk₂ hA₂ Cl w La Nc gam vol ep Vs io xs a
      hlat hP Y hY f hcls
    have hrd' : Formalism.L2.PjFree.rdU U f k x = evR Xo c f (unC U k ⟨x, hx⟩) := dif_pos hx
    rw [hcv x hx y₂ A₂ mk₂ hmk₂ hA₂] at hval
    rw [hrd', hval, mul_comm (cv mk₂), _root_.mul_assoc]
    rfl
