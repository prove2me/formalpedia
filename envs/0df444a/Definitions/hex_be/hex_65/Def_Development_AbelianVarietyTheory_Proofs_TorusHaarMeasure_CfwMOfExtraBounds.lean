-- Prove2me | Definitions.hex_be.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_CfwMOfExtraBounds
-- name    : Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_CfwMOfExtraBounds
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T08:03:35.28849+00:00
-- url     : https://prove2.me/theorems/be65bcdf-9a44-5db8-a185-76ba06ceaa4b
-- title:
--   Cfw MOf Extra Bounds
-- statement:
--   Definitions and structural lemmas for Cfw MOf Extra Bounds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/CfwMOfExtraBounds.lean

import Mathlib
import Definitions.hex_1f.hex_e5.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_LowSpanCombinations
import Definitions.hex_b0.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_BasePsiLeviLowerBound
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_6b.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfS
import Definitions.hex_89.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicThreshold
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_a2.hex_42.Def_Development_AbelianVarietyTheory_Counterexamples_UpperHalfSurvey_MemSSgtOfZeroOnDom
import Definitions.hex_c1.hex_37.Def_Development_AbelianVarietyTheory_Counterexamples_UpperHalfSurvey_CoordDifferentiableAt
import Theorems.hex_b1.hex_1f.Thm_GlobalTheory_FJCheck_fj_congr
import Theorems.hex_4a.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_invF_mem
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_30.hex_b2.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_oneF_mem
import Theorems.hex_83.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_rmul_assoc
import Theorems.hex_54.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_rmul_invF
import Theorems.hex_d2.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_rmul_oneF
import Theorems.hex_8b.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoS_dom_lact
import Theorems.hex_b3.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoS_dom_rmul
import Theorems.hex_d4.hex_dc.Thm_ReciprocityTheory_ChartRestriction_G_FD_BoundedSectionAlgebra_bdd_add
import Theorems.hex_25.hex_cc.Thm_ReciprocityTheory_ChartRestriction_G_FD_BoundedSectionAlgebra_bdd_smul
import Theorems.hex_f5.hex_ef.Thm_ReciprocityTheory_ChartRestriction_G_FD_BoundedSectionAlgebra_bdd_zero
import Theorems.hex_a2.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_FD_BoundedSectionAlgebra_fj_add
import Theorems.hex_f6.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_BoundedSectionAlgebra_fj_smul
import Theorems.hex_5e.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_FD_BoundedSectionAlgebra_fj_zero
import Theorems.hex_16.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_FD_BoundedSectionAlgebra_nfac_nonneg
import Theorems.hex_88.hex_d6.Thm_ReciprocityTheory_ChartRestriction_G_FD_BoundedSectionAlgebra_pnorm_eq
import Theorems.hex_72.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_FD_BoundedSectionAlgebra_pnorm_nonneg
import Theorems.hex_a8.hex_02.Thm_ReciprocityTheory_ChartRestriction_G_FD_FourierCoefficientMatrices_pnorm_eq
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
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero


set_option autoImplicit false
namespace GlobalTheory.FlatCompare
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates
open GlobalTheory.IndefiniteRowSideFullHecke.LowSpanCombinations
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
theorem lact_one_torus_haar_measure (X : Data E r) (x : Frame X.Ψ r) : lact (1 : GL (Fin r) E) x = x := by
  funext τ
  show ((1 : GL (Fin r) E) : Matrix (Fin r) (Fin r) E).map τ.1 * mat x τ = mat x τ
  rw [Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
theorem lact_lact_eq_lact_mul (X : Data E r) (γ γ' : GL (Fin r) E) (x : Frame X.Ψ r) :
    lact (γ * γ') x = lact γ (lact γ' x) := by
  funext τ
  show ((γ * γ' : GL (Fin r) E) : Matrix (Fin r) (Fin r) E).map τ.1 * mat x τ =
    (γ : Matrix (Fin r) (Fin r) E).map τ.1 * ((γ' : Matrix (Fin r) (Fin r) E).map τ.1 * mat x τ)
  rw [Units.val_mul, Matrix.map_mul, Matrix.mul_assoc]
theorem rmul_lact_comm' (X : Data E r) (γ : GL (Fin r) E) (x b : Frame X.Ψ r) :
    rmul (lact γ x) b = lact γ (rmul x b) := by
  funext τ
  show ((γ : Matrix (Fin r) (Fin r) E).map τ.1 * mat x τ) * mat b τ =
    (γ : Matrix (Fin r) (Fin r) E).map τ.1 * (mat x τ * mat b τ)
  rw [Matrix.mul_assoc]
theorem samePt_symm (X : Data E r) {x y : Frame X.Ψ r} (h : SamePt X x y) : SamePt X y x := by
  obtain ⟨γ, hγ, b, hb, rfl⟩ := h
  refine ⟨γ⁻¹, inv_mem hγ, ExtFPf.invF X b, ExtFPf.invF_mem X hb, ?_⟩
  rw [rmul_lact_comm', ← lact_lact_eq_lact_mul, inv_mul_cancel, lact_one_torus_haar_measure, ExtFPf.rmul_assoc,
    ExtFPf.rmul_invF X hb, ExtFPf.rmul_oneF]
theorem samePt_trans (X : Data E r) {x y z : Frame X.Ψ r} (h : SamePt X x y) (h' : SamePt X y z) :
    SamePt X x z := by
  obtain ⟨γ, hγ, b, hb, rfl⟩ := h
  obtain ⟨γ', hγ', b', hb', rfl⟩ := h'
  refine ⟨γ' * γ, mul_mem hγ' hγ, rmul b b', ExtFPf.mul_mem X hb hb', ?_⟩
  rw [rmul_lact_comm', ExtFPf.rmul_assoc, lact_lact_eq_lact_mul]
theorem continuous_act (X : Data E r) (γ : GL (Fin r) E) (b : Frame X.Ψ r) :
    Continuous fun x : Frame X.Ψ r => lact γ (rmul x b) := by
  refine continuous_pi fun τ => ?_
  show Continuous fun x : Frame X.Ψ r =>
    ((γ : Matrix (Fin r) (Fin r) E).map τ.1 * (mat x τ * mat b τ) : Matrix (Fin r) (Fin r) ℂ)
  exact continuous_const.matrix_mul ((continuous_apply τ).matrix_mul continuous_const)
theorem offNbhd_iff (X : Data E r) {ι : Type} {P : ι → Frame X.Ψ r} (hP : ∀ k, P k ∈ X.dom)
    (Φ : ℝ → Frame X.Ψ r → Prop) :
    (∀ U : Set (Frame X.Ψ r), IsOpen U → (∀ k, P k ∈ U) → ∃ C : ℝ, ∀ x ∈ X.dom,
      (∀ u ∈ U, u ∈ X.dom → ¬ SamePt X u x) → Φ C x) ↔
    ∀ U : Set (Frame X.Ψ r), IsOpen U → (∀ k, P k ∈ U) →
      (∀ x ∈ U, ∀ γ ∈ X.Γ, ∀ b ∈ Bor X.Ψ r, lact γ (rmul x b) ∈ U) →
      ∃ K : ℝ, ∀ x ∈ X.dom, x ∉ U → Φ K x := by
  constructor
  · intro H U hU hPU hsat
    obtain ⟨C, hC⟩ := H U hU hPU
    refine ⟨C, fun x hx hxU => hC x hx fun u hu _ hux => hxU ?_⟩
    obtain ⟨γ, hγ, b, hb, rfl⟩ := hux
    exact hsat u hu γ hγ b hb
  · intro H U hU hPU
    have hopen : IsOpen {y | ∃ γ ∈ X.Γ, ∃ b ∈ Bor X.Ψ r, lact γ (rmul y b) ∈ U} := by
      have e : {y | ∃ γ ∈ X.Γ, ∃ b ∈ Bor X.Ψ r, lact γ (rmul y b) ∈ U} =
          ⋃ γ ∈ X.Γ, ⋃ b ∈ Bor X.Ψ r, (fun y => lact γ (rmul y b)) ⁻¹' U := by
        ext y
        simp
      rw [e]
      exact isOpen_biUnion fun γ _ => isOpen_biUnion fun b _ => hU.preimage (continuous_act X γ b)
    have hmem : ∀ k, P k ∈ {y | ∃ γ ∈ X.Γ, ∃ b ∈ Bor X.Ψ r, lact γ (rmul y b) ∈ U} := fun k =>
      ⟨1, one_mem _, ExtFPf.oneF X, ExtFPf.oneF_mem X, by
        rw [ExtFPf.rmul_oneF, lact_one_torus_haar_measure]; exact hPU k⟩
    have hsat : ∀ x ∈ {y | ∃ γ ∈ X.Γ, ∃ b ∈ Bor X.Ψ r, lact γ (rmul y b) ∈ U}, ∀ γ ∈ X.Γ,
        ∀ b ∈ Bor X.Ψ r, lact γ (rmul x b) ∈ {y | ∃ γ ∈ X.Γ, ∃ b ∈ Bor X.Ψ r, lact γ (rmul y b) ∈ U} := by
      rintro y ⟨γ0, hγ0, b0, hb0, hy⟩ γ hγ b hb
      have hs1 : SamePt X y (lact γ (rmul y b)) := ⟨γ, hγ, b, hb, rfl⟩
      have hs2 : SamePt X y (lact γ0 (rmul y b0)) := ⟨γ0, hγ0, b0, hb0, rfl⟩
      obtain ⟨γ', hγ', b', hb', e⟩ := samePt_trans X (samePt_symm X hs1) hs2
      exact ⟨γ', hγ', b', hb', by rw [← e]; exact hy⟩
    obtain ⟨K, hK⟩ := H _ hopen hmem hsat
    refine ⟨K, fun x hx hxU => hK x hx ?_⟩
    rintro ⟨γ, hγ, b, hb, hu⟩
    have hs : SamePt X x (lact γ (rmul x b)) := ⟨γ, hγ, b, hb, rfl⟩
    exact hxU _ hu (OntoS.dom_lact X hγ (OntoS.dom_rmul X hx hb)) (samePt_symm X hs)
theorem sqrt_le_iff {α : Type} (D : Set α) (p : α → Prop) {f g : α → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hg : ∀ x, 0 ≤ g x) :
    (∃ C : ℝ, ∀ x ∈ D, p x → √(f x) ≤ C * √(g x)) ↔ ∃ K : ℝ, ∀ x ∈ D, p x → f x ≤ K * g x := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C ^ 2, fun x hx hpx => ?_⟩
    calc f x = √(f x) ^ 2 := (Real.sq_sqrt (hf x)).symm
      _ ≤ (C * √(g x)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hC x hx hpx) 2
      _ = C ^ 2 * g x := by rw [mul_pow, Real.sq_sqrt (hg x)]
  · rintro ⟨K, hK⟩
    refine ⟨√(max K 0), fun x hx hpx => ?_⟩
    rw [← Real.sqrt_mul (le_max_right K 0)]
    exact Real.sqrt_le_sqrt ((hK x hx hpx).trans (mul_le_mul_of_nonneg_right (le_max_left K 0) (hg x)))
theorem sumSq_nonneg (X : Data E r) (L : Wt X.Ψ r) {ι : Type} [Fintype ι] (g : ι → Frame X.Ψ r → ℂ)
    (x : Frame X.Ψ r) : 0 ≤ ∑ j, X.pnorm L (g j) x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem wLeS_iff (X : Data E r) (L : Wt X.Ψ r) {N : ℕ} (w : Fin N → Frame X.Ψ r → ℂ)
    (s : Fin (nd X) → Frame X.Ψ r → ℂ) {δ : ℕ} {P : Fin δ → Frame X.Ψ r} (hP : ∀ k, P k ∈ X.dom) :
    (∀ U : Set (Frame X.Ψ r), IsOpen U → (∀ k, P k ∈ U) → ∃ C : ℝ, ∀ x ∈ X.dom,
      (∀ u ∈ U, u ∈ X.dom → ¬ SamePt X u x) → famNorm X L w x ≤ C * famNorm X L s x) ↔
    ∀ U : Set (Frame X.Ψ r), IsOpen U → (∀ k, P k ∈ U) →
      (∀ x ∈ U, ∀ γ ∈ X.Γ, ∀ b ∈ Bor X.Ψ r, lact γ (rmul x b) ∈ U) →
      ∃ K : ℝ, ∀ x ∈ X.dom, x ∉ U → ∑ k, X.pnorm L (w k) x ^ 2 ≤ K * ∑ k, X.pnorm L (s k) x ^ 2 := by
  refine (offNbhd_iff X hP (fun C x => famNorm X L w x ≤ C * famNorm X L s x)).trans ?_
  refine forall_congr' fun U => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => ?_
  exact sqrt_le_iff X.dom (fun x => x ∉ U) (fun x => sumSq_nonneg X L w x) (fun x => sumSq_nonneg X L s x)
theorem wLe_iff (X : Data E r) (L : Wt X.Ψ r) {N : ℕ} (w : Fin N → Frame X.Ψ r → ℂ)
    (w0 : Frame X.Ψ r → ℂ) (s : Fin (nd X) → Frame X.Ψ r → ℂ) :
    (∃ C : ℝ, ∀ x ∈ X.dom,
      famNorm X L w x ≤ C * famNorm X L (fun o : Option (Fin (nd X)) => o.elim w0 s) x) ↔
    ∃ K : ℝ, ∀ x ∈ X.dom, ∑ k, X.pnorm L (w k) x ^ 2 ≤
      K * (X.pnorm L w0 x ^ 2 + ∑ k, X.pnorm L (s k) x ^ 2) := by
  have e : ∀ x, famNorm X L (fun o : Option (Fin (nd X)) => o.elim w0 s) x =
      √(X.pnorm L w0 x ^ 2 + ∑ k, X.pnorm L (s k) x ^ 2) := fun x => by
    simp [famNorm, Fintype.sum_option]
  have h := sqrt_le_iff X.dom (fun _ => True) (f := fun x => ∑ k, X.pnorm L (w k) x ^ 2)
    (g := fun x => X.pnorm L w0 x ^ 2 + ∑ k, X.pnorm L (s k) x ^ 2)
    (fun x => sumSq_nonneg X L w x) (fun x => add_nonneg (sq_nonneg _) (sumSq_nonneg X L s x))
  simp only [true_implies] at h
  simp only [e]
  exact h
theorem coord_iff {n : ℕ} (f : V n → V n) :
    (∃ T : V n ≃L[ℂ] V n, HasFDerivAt f (T : V n →L[ℂ] V n) 0) ↔ (fderiv ℂ f 0).det ≠ 0 := by
  constructor
  · rintro ⟨T, hT⟩
    rw [hT.fderiv]
    exact (LinearEquiv.isUnit_det' T.toLinearEquiv).ne_zero
  · intro h
    have hd : DifferentiableAt ℂ f 0 := by
      by_contra hnd
      rw [fderiv_zero_of_not_differentiableAt hnd] at h
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        have hc : f = fun _ => f 0 := funext fun v => congrArg f (PiLp.ext fun i => Fin.elim0 i)
        rw [hc] at hnd
        exact hnd (differentiableAt_const _)
      · apply h
        change LinearMap.det ((0 : V n →L[ℂ] V n) : V n →ₗ[ℂ] V n) = 0
        rw [ContinuousLinearMap.toLinearMap_zero, LinearMap.det_zero, finrank_euclideanSpace_fin,
          zero_pow hn.ne']
    refine ⟨(fderiv ℂ f 0).toContinuousLinearEquivOfDetNeZero h, ?_⟩
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact hd.hasFDerivAt
theorem comb_le (X : Data E r) (L : Wt X.Ψ r) {N : ℕ} {w : Fin N → Frame X.Ψ r → ℂ}
    {f : Frame X.Ψ r → ℂ} (h : IsComb X w f) :
    ∃ K : ℝ, ∀ x ∈ X.dom, X.pnorm L f x ^ 2 ≤ K * ∑ k, X.pnorm L (w k) x ^ 2 := by
  obtain ⟨c, hc⟩ := h
  refine ⟨∑ j, ‖c j‖ ^ 2, fun x hx => ?_⟩
  have key : X.pnorm L f x ≤ ∑ j, ‖c j‖ * X.pnorm L (w j) x := by
    rw [BoundedSectionAlgebra.pnorm_eq, hc x hx]
    calc ‖∑ j, c j * w j x‖ * X.nfac L x ≤ (∑ j, ‖c j‖ * ‖w j x‖) * X.nfac L x :=
          mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans (le_of_eq (by simp only [norm_mul])))
            (BoundedSectionAlgebra.nfac_nonneg X L x)
      _ = ∑ j, ‖c j‖ * X.pnorm L (w j) x := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [BoundedSectionAlgebra.pnorm_eq]
          ring
  calc X.pnorm L f x ^ 2 ≤ (∑ j, ‖c j‖ * X.pnorm L (w j) x) ^ 2 :=
        pow_le_pow_left₀ (BoundedSectionAlgebra.pnorm_nonneg X L f x) key 2
    _ ≤ (∑ j, ‖c j‖ ^ 2) * ∑ j, X.pnorm L (w j) x ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
theorem mem_SSgt_congr (X : Data E r) {L : Wt X.Ψ r} {a : ℝ} {f g : Frame X.Ψ r → ℂ}
    (h : ∀ x ∈ X.dom, f x = g x) (hg : g ∈ X.SSgt L a) : f ∈ X.SSgt L a := by
  obtain ⟨⟨⟨⟨hd, hb, hγ⟩, C, hC⟩, h0⟩, h1⟩ := hg
  have hsec : X.IsSec L f :=
    ⟨hd.congr h, fun x hx b hb' => by
      rw [h _ (OntoS.dom_rmul X hx hb'), h x hx, hb x hx b hb'], fun γ hγ' x hx => by
      rw [h _ (OntoS.dom_lact X hγ' hx), h x hx, hγ γ hγ' x hx]⟩
  refine ⟨⟨⟨hsec, C, fun x hx => ?_⟩, fun ξ hξ x hx => ?_⟩, fun ξ hξ ν hν x hx => ?_⟩
  · rw [BoundedSectionAlgebra.pnorm_eq, h x hx, ← BoundedSectionAlgebra.pnorm_eq]
    exact hC x hx
  · rw [GlobalTheory.FJCheck.fj_congr X L hξ 0 h hx]
    exact h0 ξ hξ x hx
  · rw [GlobalTheory.FJCheck.fj_congr X L hξ ν h hx]
    exact h1 ξ hξ ν hν x hx
theorem zero_mem_SSgt (X : Data E r) (L : Wt X.Ψ r) (a : ℝ) :
    (0 : Frame X.Ψ r → ℂ) ∈ X.SSgt L a :=
  ⟨⟨BoundedSectionAlgebra.bdd_zero X L, fun ξ _ x _ => BoundedSectionAlgebra.fj_zero X L ξ x 0⟩,
    fun ξ _ ν _ x _ => BoundedSectionAlgebra.fj_zero X L ξ x ν⟩
theorem add_mem_SSgt (X : Data E r) {L : Wt X.Ψ r} {a : ℝ} {P Q : Frame X.Ψ r → ℂ}
    (hP : P ∈ X.SSgt L a) (hQ : Q ∈ X.SSgt L a) : P + Q ∈ X.SSgt L a :=
  ⟨⟨BoundedSectionAlgebra.bdd_add X hP.1.1 hQ.1.1, fun ξ hξ x hx => by
      rw [BoundedSectionAlgebra.fj_add X hP.1.1 hQ.1.1 hξ hx, hP.1.2 ξ hξ x hx, hQ.1.2 ξ hξ x hx, add_zero]⟩,
    fun ξ hξ ν hν x hx => by
      rw [BoundedSectionAlgebra.fj_add X hP.1.1 hQ.1.1 hξ hx, hP.2 ξ hξ ν hν x hx, hQ.2 ξ hξ ν hν x hx, add_zero]⟩
theorem smul_mem_SSgt (X : Data E r) {L : Wt X.Ψ r} {a : ℝ} (z : ℂ) {P : Frame X.Ψ r → ℂ}
    (hP : P ∈ X.SSgt L a) : z • P ∈ X.SSgt L a :=
  ⟨⟨BoundedSectionAlgebra.bdd_smul X z hP.1.1, fun ξ hξ x hx => by
      rw [BoundedSectionAlgebra.fj_smul, hP.1.2 ξ hξ x hx, mul_zero]⟩,
    fun ξ hξ ν hν x hx => by rw [BoundedSectionAlgebra.fj_smul, hP.2 ξ hξ ν hν x hx, mul_zero]⟩
theorem comb_mem_SSgt (X : Data E r) {L : Wt X.Ψ r} {a : ℝ} {N : ℕ} {w : Fin N → Frame X.Ψ r → ℂ}
    (hw : ∀ k, w k ∈ X.SSgt L a) {f : Frame X.Ψ r → ℂ} (h : IsComb X w f) : f ∈ X.SSgt L a := by
  obtain ⟨c, hc⟩ := h
  have hsum : (∑ j, c j • w j) ∈ X.SSgt L a :=
    Finset.sum_induction _ (· ∈ X.SSgt L a) (fun P Q hP hQ => add_mem_SSgt X hP hQ)
      (zero_mem_SSgt X L a) fun j _ => smul_mem_SSgt X (c j) (hw j)
  refine mem_SSgt_congr X (fun x hx => ?_) hsum
  rw [hc x hx]
  simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
def toFlatM {X : Data E r} (Xa : ArchInM X) {w0 : Frame X.Ψ r → ℂ} {s : Fin (nd X) → Frame X.Ψ r → ℂ}
    {del : ℕ} {P : Fin del → Frame X.Ψ r} (h : IsFlat X Xa.L Xa.w w0 s P) : FlatM X Xa where
  w0 := w0
  s := s
  weightForm_vanishes := comb_mem_SSgt X Xa.w_van h.base_weight_isComb
  s_van k := comb_mem_SSgt X Xa.w_van (h.s_comb k)
  δ := del
  xs := P
  xs_mem := h.rep_mem
  S_eq := h.zero_iff
  xs_inj j j' γ hγ b hb e := h.rep_inj j j' ⟨γ, hγ, b, hb, e⟩
  w0_ne := h.w0_ne
  coord j := (coord_iff (zMap X w0 s (P j))).1 (h.coord j)
  w_le := (wLe_iff X Xa.L Xa.w w0 s).1 h.weight_le_base_weight
  denom_le_family := comb_le X Xa.L h.base_weight_isComb
  s_le_w := by
    choose K hK using fun k => comb_le X Xa.L (h.s_comb k)
    exact ⟨∑ k, K k, fun x hx => by
      rw [Finset.sum_mul]; exact Finset.sum_le_sum fun k _ => hK k x hx⟩
  family_le_coords := (wLeS_iff X Xa.L Xa.w s h.rep_mem).1 h.family_le_coords
end
end GlobalTheory.FlatCompare


