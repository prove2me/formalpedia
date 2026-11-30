-- Prove2me | solution 1 for GlobalTheory.KeyNormalForm.normal_form_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:25:50.698596+00:00
-- url     : https://prove2.me/submissions/f42cd090-eec7-4b4d-8b15-b09cf63e9290

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Definitions.hex_b7.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsUnitOfLagrangian
import Definitions.hex_ca.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LintegralLintegralNormSqRiemannTheta
import Definitions.hex_1d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SemicharacterSqEqOneOfSymmetric
import Definitions.hex_1d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_NormalFormOfParts
import Theorems.hex_33.hex_ac.Thm_GlobalTheory_KeyNormalForm_exists_coordinates
import Theorems.hex_bd.hex_9a.Thm_GlobalTheory_KeyNormalForm_isRig_change
import Theorems.hex_5b.hex_89.Thm_GlobalTheory_KeyNormalForm_isFn_change
import Theorems.hex_f0.hex_ea.Thm_GlobalTheory_KeyNormalForm_isDiff_change
import Theorems.hex_45.hex_de.Thm_GlobalTheory_KeyNormalForm_weight_eq
import Theorems.hex_61.hex_7c.Thm_GlobalTheory_KeyNormalForm_weight_periodic
import Theorems.hex_60.hex_6c.Thm_GlobalTheory_KeyNormalForm_det_rows
import Theorems.hex_c1.hex_b5.Thm_GlobalTheory_KeyNormalForm_constant_eq
import Theorems.hex_b3.hex_66.Thm_GlobalTheory_KeyNormalForm_det_ne_zero_of_basis
import Theorems.hex_f3.hex_ec.Thm_GlobalTheory_ThetaNorm_integral_norm_sq_thetaChar
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_43.hex_93.Thm_GlobalTheory_semicharacter_sq_eq_one_of_symmetric
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.KeyNormalForm
namespace GlobalTheory.KeyNormalForm
theorem _root_.solution
    (hcmp : ThetaUnifAV → ∀ (P : Out.PolAV (Sp ℂ)) (rig : LB.Gen (P.L.pull (eSec P.A))), rig.IsGen →
    ∀ (u : HolUnif P.A P.L P.g) (Hm : Matrix (Fin P.g) (Fin P.g) ℂ) (χ : u.Λ → ℂ), u.IsAH Hm χ →
    (∃ Ef : LinearMap.BilinForm ℤ u.Λ, (∀ a b : u.Λ, (Ef a b : ℝ) = (hermForm Hm a b).im) ∧ Function.Bijective Ef) ∧
    (∀ v, IsTangent v → ∃! w, u.IsDiff w v) ∧ (∀ w, ∃! v, IsTangent v ∧ u.IsDiff w v))
    (hlin : ∀ (A : Over (Sp ℂ)) [GrpObj A], IsAbelianScheme A → ∀ (L : LB A.left) (g n : ℕ) (u : HolUnif A L g)
    (v : Fin n → (epsR ℂ ⟶ A)) (W : Fin n → Fin g → ℂ) (c : Fin n → ℂ) (w : epsR ℂ ⟶ A),
    (∀ i, IsTangent (v i)) → (∀ i, u.IsDiff (W i) (v i)) → IsLieComb c v w → u.IsDiff (∑ i, c i • W i) w)
    (hsec : ∀ (x : KeyIn ℂ) (u : HolUnif x.P.A x.P.L x.P.g) (Hm : Matrix (Fin x.P.g) (Fin x.P.g) ℂ) (χ : u.Λ → ℂ)
    (θ : (Fin x.P.g → ℂ) → ℂ), u.IsAH Hm χ → u.IsFn x.th θ → u.IsThetaFn Hm χ 1 θ ∧ θ ≠ 0)
    (hline : ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (α : (Fin g → ℤ) → (Fin g → ℤ) → ℂ) (f : (Fin g → ℂ) → ℂ),
    τ.IsSymm → (τ.map Complex.im).PosDef → (∀ m n, α m n ^ 2 = 1) → Differentiable ℂ f → f ≠ 0 →
    (∀ (m n : Fin g → ℤ) (l z : Fin g → ℂ), l = (fun i => (m i : ℂ)) + τ.mulVec (fun i => (n i : ℂ)) →
      f (z + l) = α m n * Complex.exp (Real.pi * hermForm ((τ.map Complex.im)⁻¹.map fun x : ℝ => (x : ℂ)) z l +
        Real.pi / 2 * hermForm ((τ.map Complex.im)⁻¹.map fun x : ℝ => (x : ℂ)) l l) * f z) →
    ∃ (a b : Fin g → ℝ) (c : ℂ), (∀ i, a i = 0 ∨ a i = 1 / 2) ∧ (∀ i, b i = 0 ∨ b i = 1 / 2) ∧ c ≠ 0 ∧
      ∀ z, f z = c * (Complex.exp (Real.pi / 2 * (z ⬝ᵥ ((τ.map Complex.im)⁻¹.map fun x : ℝ => (x : ℂ)).mulVec z)) *
        thetaChar τ (fun i => (a i : ℂ)) (fun i => (b i : ℂ)) z))
    (hvol : ∀ (g : ℕ) (Λ : Submodule ℤ (Fin g → ℂ)) (φ : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)) (τ : Matrix (Fin g) (Fin g) ℂ),
    (τ.map Complex.im).PosDef →
    (∀ z, φ z ∈ Λ ↔ ∃ m n : Fin g → ℤ, z = (fun i => (m i : ℂ)) + τ.mulVec (fun i => (n i : ℂ))) →
    ∀ Fd : Set (Fin g → ℂ), IsAddFundamentalDomain Λ Fd volume →
    (volume Fd).toReal = ‖LinearMap.det (φ : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ))‖ ^ 2 * (τ.map Complex.im).det)
    (havg : ∀ (g : ℕ) (Λ : Submodule ℤ (Fin g → ℂ)) (φ : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)) (τ : Matrix (Fin g) (Fin g) ℂ),
    (τ.map Complex.im).PosDef →
    (∀ z, φ z ∈ Λ ↔ ∃ m n : Fin g → ℤ, z = (fun i => (m i : ℂ)) + τ.mulVec (fun i => (n i : ℂ))) →
    ∀ Fd : Set (Fin g → ℂ), IsAddFundamentalDomain Λ Fd volume →
    ∀ F : (Fin g → ℂ) → ℝ, (∀ (l : Λ) z, F (z + l) = F z) →
    ∫ z in Fd, F z = (volume Fd).toReal * ∫ p in Set.pi Set.univ (fun _ : Fin g ⊕ Fin g => Set.Ico (0 : ℝ) 1),
      F (φ ((fun i => (p (.inl i) : ℂ)) + τ.mulVec (fun i => (p (.inr i) : ℂ))))) :
    ThetaUnifAV → ∀ (x : KeyIn ℂ) (u : HolUnif x.P.A x.P.L x.P.g) (Hm W : Matrix (Fin x.P.g) (Fin x.P.g) ℂ) (χ : u.Λ → ℂ)
      (θ : (Fin x.P.g → ℂ) → ℂ) (Fd : Set (Fin x.P.g → ℂ)) (nth nη : ℝ),
      u.IsAH Hm χ → u.IsRig x.rig → u.IsFn x.th θ → (∀ i, u.IsDiff (W i) (x.v i)) →
      IsAddFundamentalDomain u.Λ Fd volume →
      nth = (∫ z in Fd, ‖θ z‖ ^ 2 * Real.exp (-Real.pi * (z ⬝ᵥ Hm.mulVec (star z)).re)) / (volume Fd).toReal →
      nη = (volume Fd).toReal / (Real.pi ^ x.P.g * ‖W.det‖ ^ 2) →
      ∃ (u' : HolUnif x.P.A x.P.L x.P.g) (τ M : Matrix (Fin x.P.g) (Fin x.P.g) ℂ) (a b : Fin x.P.g → ℂ) (c : ℂ),
        τ.IsSymm ∧ (τ.map Complex.im).PosDef ∧ (∀ i, a i = 0 ∨ a i = 1 / 2) ∧ (∀ i, b i = 0 ∨ b i = 1 / 2) ∧
        (∀ z, z ∈ u'.Λ ↔ ∃ m n : Fin x.P.g → ℤ, z = (fun i => (m i : ℂ)) + τ.mulVec (fun i => (n i : ℂ))) ∧
        u'.IsRig x.rig ∧ c ≠ 0 ∧ u'.IsFn x.th (fun z => c * thetaChar τ a b z) ∧ M.det ≠ 0 ∧
        (∀ i, u'.IsDiff ((2 * Real.pi * Complex.I)⁻¹ • M i) (x.v i)) ∧
        ‖M.det ^ 4 / c ^ 8‖ * nth ^ 4 * nη ^ 2 = (2 * Real.pi) ^ (2 * x.P.g) := by
  intro hT x u Hm W χ θ Fd nth nη hAH hrig hfn hW hFd hnth hnη
  obtain ⟨⟨Ef, hE, hbij⟩, h₁, h₂⟩ := hcmp hT x.P x.rig x.rig_gen u Hm χ hAH
  have hWdet := det_ne_zero_of_basis hlin x u W hW h₁ h₂
  obtain ⟨⟨hθd, hθl⟩, hθ0⟩ := hsec x u Hm χ θ hAH hfn
  have := u.discrete
  obtain ⟨φ, τ, hs, hp, hΛ, hH⟩ := exists_coordinates u.Λ u.full Hm Ef hAH.1 hAH.2.1 hE hbij
  let ψ := φ.toContinuousLinearEquiv
  obtain ⟨a, b, c, ha, hb, hc, hθ⟩ := hline x.P.g τ
    (fun m n => χ ⟨φ ((fun i => (m i : ℂ)) + τ.mulVec (fun i => (n i : ℂ))), (hΛ _).2 ⟨m, n, rfl⟩⟩)
    (fun z => θ (φ z)) hs hp (fun m n => semicharacter_sq_eq_one_of_symmetric x.P u Hm χ hAH _)
    (hθd.comp ψ.differentiable)
    (fun h => hθ0 (funext fun z => by simpa using congrFun h (φ.symm z)))
    (fun m n l z hl => by
      subst hl
      have := hθl ⟨_, (hΛ _).2 ⟨m, n, rfl⟩⟩ (φ z)
      rw [pow_one, hH, hH, ← map_add] at this
      exact this)
  have hQ : Differentiable ℂ fun z : Fin x.P.g → ℂ =>
      (Real.pi : ℂ) / 2 * (z ⬝ᵥ (CanTh.imInv τ).mulVec z) := by
    simp only [dotProduct, Matrix.mulVec]
    fun_prop
  have hπ : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  let M : Matrix (Fin x.P.g) (Fin x.P.g) ℂ := Matrix.of fun i => (2 * Real.pi * Complex.I : ℂ) • φ.symm (W i)
  have hM : ∀ i, W i = φ ((2 * Real.pi * Complex.I : ℂ)⁻¹ • M i) := fun i => by
    change _ = φ ((2 * Real.pi * Complex.I : ℂ)⁻¹ • (2 * Real.pi * Complex.I : ℂ) • φ.symm (W i))
    rw [inv_smul_smul₀ hπ, φ.apply_symm_apply]
  have hdet := det_rows φ.toLinearMap _ M W hM
  have hMdet : M.det ≠ 0 := fun h => hWdet (by rw [hdet, h]; simp)
  have hφdet : LinearMap.det φ.toLinearMap ≠ 0 := fun h => hWdet (by rw [hdet, h]; simp)
  refine ⟨change u ψ _ hQ, τ, M, fun i => a i, fun i => b i, c, hs, hp,
    fun i => (ha i).imp (fun h => by simp [h]) (fun h => by simp [h]),
    fun i => (hb i).imp (fun h => by simp [h]) (fun h => by simp [h]), hΛ,
    isRig_change u ψ _ hQ (by simp) hrig, hc,
    isFn_change u ψ _ hQ hfn fun z => (hθ z).trans (by rw [_root_.mul_assoc, mul_comm (Complex.exp _)]; rfl),
    hMdet, fun i => isDiff_change u ψ _ hQ (by have := hW i; rwa [hM] at this), ?_⟩
  have hv := hvol _ u.Λ φ τ hp hΛ Fd hFd
  have hv0 : (volume Fd).toReal ≠ 0 := by
    rw [hv]
    exact mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.2 hφdet)) hp.det_pos.ne'
  have hI := havg _ u.Λ φ τ hp hΛ Fd hFd (fun z => ‖θ z‖ ^ 2 * Real.exp (-Real.pi * (hermForm Hm z z).re))
    (fun l z => by rw [hθl]; exact weight_periodic hAH.1 (hAH.2.2.1 l) z l)
  have hn : nth = ‖c‖ ^ 2 * (Real.sqrt (2 ^ x.P.g * (τ.map Complex.im).det))⁻¹ := by
    rw [hnth, div_eq_iff hv0, mul_comm _ (volume Fd).toReal]
    refine hI.trans ?_
    rw [← ThetaNorm.integral_norm_sq_thetaChar _ τ a b hs hp, ← integral_const_mul (‖c‖ ^ 2)]
    congr 2
    funext p
    rw [hH, hθ]
    exact weight_eq hp _ _ c _ rfl
  have hWn : ‖W.det‖ = ((2 * Real.pi)⁻¹) ^ x.P.g * ‖M.det‖ * ‖LinearMap.det φ.toLinearMap‖ := by
    rw [hdet, norm_mul, norm_mul, norm_pow, norm_inv]
    rw [show ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi by simp [abs_of_pos Real.pi_pos]]
  rw [hn, hnη, hv, hWn, norm_div, norm_pow, norm_pow]
  exact constant_eq _ (norm_pos_iff.2 hMdet) (norm_pos_iff.2 hc) (norm_pos_iff.2 hφdet) hp.det_pos
end GlobalTheory.KeyNormalForm
