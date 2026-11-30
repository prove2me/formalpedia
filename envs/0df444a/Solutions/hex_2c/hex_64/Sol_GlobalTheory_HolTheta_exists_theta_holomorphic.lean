-- Prove2me | solution 1 for GlobalTheory.HolTheta.exists_theta_holomorphic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T06:31:01.668379+00:00
-- url     : https://prove2.me/submissions/a4114d48-2e74-45bc-a196-d9f2726f4acc

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5b.hex_24.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DualRestrictSurjectiveOfIsTorsionFreeQuotient
import Definitions.hex_b7.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsUnitOfLagrangian
import Definitions.hex_c4.hex_85.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DifferentiableOnLeftInverse
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Definitions.hex_bb.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaHolomorphic
import Theorems.hex_52.hex_3e.Thm_GlobalTheory_HolTheta_normal_form
import Theorems.hex_05.hex_43.Thm_GlobalTheory_HolTheta_canMult_add
import Theorems.hex_ba.hex_b0.Thm_GlobalTheory_HolTheta_eq_of_cocycle
import Theorems.hex_f1.hex_5a.Thm_GlobalTheory_CanTh_canTh_add_period
import Theorems.hex_02.hex_21.Thm_GlobalTheory_CanTh_canTh_ne_zero
import Theorems.hex_84.hex_f7.Thm_GlobalTheory_CanTh_canTh_translate
import Theorems.hex_06.hex_77.Thm_GlobalTheory_CanTh_differentiableOn_thetaChar
import Theorems.hex_a5.hex_ed.Thm_GlobalTheory_CanTh_differentiable_canTh
import Theorems.hex_57.hex_3b.Thm_GlobalTheory_CanTh_mem_thetaDomain
import Theorems.hex_4c.hex_ef.Thm_GlobalTheory_IsSymplecticBasisOfType_apply_eq_sum
import Theorems.hex_49.hex_69.Thm_GlobalTheory_IsSymplecticBasisOfType_finrank_eq
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_0b.hex_9d.Thm_GlobalTheory_IsSymplecticBasis_apply_eq_sum
import Theorems.hex_64.hex_19.Thm_GlobalTheory_IsSymplecticBasis_left_left
import Theorems.hex_dc.hex_61.Thm_GlobalTheory_IsSymplecticBasis_right_left
import Theorems.hex_5c.hex_f8.Thm_GlobalTheory_IsSymplecticBasis_right_right
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_34.hex_61.Thm_GlobalTheory_IsSymplecticFamily_right_left
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_46.hex_ed.Thm_GlobalTheory_RiemannRel_differentiableOn_left_inverse
import Theorems.hex_56.hex_32.Thm_GlobalTheory_SiegelNormalForm_form_conj
import Theorems.hex_03.hex_4a.Thm_GlobalTheory_exists_isSymplecticBasis_of_finrank
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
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


section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
namespace GlobalTheory.HolTheta
open Matrix GlobalTheory.CanTh GlobalTheory.RiemannRel
variable {g : ℕ}
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField in
open scoped CategoryTheory.Obj TensorProduct in
open Matrix in
variable {g : ℕ} in
private theorem finrank_eq_two_mul_of_discrete_spanning_embedding {La : Type} [AddCommGroup La] [Module.Free ℤ La]
    [Module.Finite ℤ La] {g : ℕ} (P : La →+ (Fin g → ℂ)) (hinj : Function.Injective P)
    (hdisc : DiscreteTopology P.range) (hspan : Submodule.span ℝ (Set.range P) = ⊤) :
    Module.finrank ℤ La = 2 * g := by
  let L : Submodule ℤ (Fin g → ℂ) := LinearMap.range P.toIntLinearMap
  haveI : DiscreteTopology L := hdisc
  haveI : IsZLattice ℝ L := ⟨by simpa [L, LinearMap.coe_range] using hspan⟩
  have h1 := ZLattice.rank ℝ L
  have h2 := (LinearEquiv.ofInjective P.toIntLinearMap hinj).finrank_eq
  rw [h2, h1, Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex, mul_comm]
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField in
open scoped CategoryTheory.Obj TensorProduct in
open Matrix in
variable {g : ℕ} in
private theorem exists_characteristics_eq_canMult_of_semicharacter {La : Type} [AddCommGroup La] {g : ℕ}
    (EF : LinearMap.BilinForm ℤ La) (bs : Module.Basis (Fin g ⊕ Fin g) ℤ La)
    (hbs : _root_.GlobalTheory.IsSymplecticBasis EF bs) (halt : EF.IsAlt) (χ : La → ℂ)
    (hpm : ∀ x, χ x = 1 ∨ χ x = -1) (hχ : ∀ x y, χ (x + y) = χ x * χ y * (-1) ^ EF x y) :
    ∃ a c : Fin g → ℝ, ∀ x, χ x = _root_.GlobalTheory.CanTh.canMult a c
      (fun j => bs.repr x (Sum.inr j)) (fun j => bs.repr x (Sum.inl j)) := by
  classical
  let a : Fin g → ℝ := fun j => if χ (bs (Sum.inr j)) = 1 then 0 else 1 / 2
  let c : Fin g → ℝ := fun j => if χ (bs (Sum.inl j)) = 1 then 0 else 1 / 2
  refine ⟨a, c, fun x => ?_⟩
  have hhalf : Complex.exp (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ)) = -1 := by
    rw [← Complex.exp_pi_mul_I]; congr 1; push_cast; ring
  have hhalf' : Complex.exp (2 * Real.pi * Complex.I * (-((1 / 2 : ℝ) : ℂ))) = -1 := by
    rw [mul_neg, Complex.exp_neg, hhalf]; norm_num
  refine _root_.GlobalTheory.HolTheta.eq_of_cocycle (ψ := fun x => _root_.GlobalTheory.CanTh.canMult a c
      (fun j => bs.repr x (Sum.inr j)) (fun j => bs.repr x (Sum.inl j))) bs
    (fun x y => (-1 : ℂ) ^ EF x y)
    (fun x y => zpow_ne_zero _ (by norm_num))
    (fun x => by rcases hpm x with h | h <;> rw [h] <;> norm_num)
    (fun x => by unfold _root_.GlobalTheory.CanTh.canMult; exact Complex.exp_ne_zero _)
    hχ (fun x y => ?_) (fun i => ?_) x
  · have hm : (fun j => bs.repr (x + y) (Sum.inr j)) =
        (fun j => bs.repr x (Sum.inr j)) + fun j => bs.repr y (Sum.inr j) := by ext j; simp
    have hn : (fun j => bs.repr (x + y) (Sum.inl j)) =
        (fun j => bs.repr x (Sum.inl j)) + fun j => bs.repr y (Sum.inl j) := by ext j; simp
    rw [hm, hn, _root_.GlobalTheory.HolTheta.canMult_add, hbs.apply_eq_sum halt]
    congr 2
    simp only [dotProduct, Finset.sum_sub_distrib]
  · rcases i with j | j
    · have hm : (fun k => bs.repr (bs (Sum.inl j)) (Sum.inr k)) = 0 := by
        ext k; simp [Finsupp.single_apply]
      have hn : (fun k => bs.repr (bs (Sum.inl j)) (Sum.inl k)) = Pi.single j 1 := by
        ext k; simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
      rw [hm, hn]
      have key : _root_.GlobalTheory.CanTh.canMult a c 0 (Pi.single j 1) =
          Complex.exp (2 * Real.pi * Complex.I * (-((c j : ℝ) : ℂ))) := by
        unfold _root_.GlobalTheory.CanTh.canMult
        congr 1
        simp [dotProduct, Pi.single_apply]
      rw [key]
      rcases hpm (bs (Sum.inl j)) with h | h
      · simp [c, h]
      · simp only [c, h, if_neg (show (-1 : ℂ) ≠ 1 by norm_num)]
        exact hhalf'.symm
    · have hm : (fun k => bs.repr (bs (Sum.inr j)) (Sum.inr k)) = Pi.single j 1 := by
        ext k; simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
      have hn : (fun k => bs.repr (bs (Sum.inr j)) (Sum.inl k)) = 0 := by
        ext k; simp [Finsupp.single_apply]
      rw [hm, hn]
      have key : _root_.GlobalTheory.CanTh.canMult a c (Pi.single j 1) 0 =
          Complex.exp (2 * Real.pi * Complex.I * ((a j : ℝ) : ℂ)) := by
        unfold _root_.GlobalTheory.CanTh.canMult
        congr 1
        simp [dotProduct, Pi.single_apply]
      rw [key]
      rcases hpm (bs (Sum.inr j)) with h | h
      · simp [a, h]
      · simp only [a, h, if_neg (show (-1 : ℂ) ≠ 1 by norm_num)]
        exact hhalf.symm
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField in
open scoped CategoryTheory.Obj TensorProduct in
open Matrix in
variable {g : ℕ} in
private theorem differentiable_matrix_mulVec (M : Matrix (Fin g) (Fin g) ℂ) :
    Differentiable ℂ (fun z : Fin g → ℂ => M *ᵥ z) :=
  (LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)).differentiable
end GlobalTheory.HolTheta
end

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.HolTheta
open Matrix GlobalTheory.CanTh GlobalTheory.RiemannRel
variable {g : ℕ}
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open scoped CategoryTheory.Obj TensorProduct
open Matrix
variable {g : ℕ}
namespace GlobalTheory.HolTheta
namespace _root_.GlobalTheory.HolTheta
theorem _root_.solution : ∀ (La : Type) [AddCommGroup La] [Module.Free ℤ La] [Module.Finite ℤ La] (EF : LinearMap.BilinForm ℤ La) (χ : La → ℂ) (g m N' : ℕ) (B : Set (Fin m → ℂ)) (P : (Fin m → ℂ) → (La →+ (Fin g → ℂ))) (Hm : (Fin m → ℂ) → Matrix (Fin g) (Fin g) ℂ), 0 < N' → Function.Bijective EF → (∀ x, χ x = 1 ∨ χ x = -1) → (∀ x y, χ (x + y) = χ x * χ y * (-1) ^ EF x y) → IsOpen B → (∀ x, DifferentiableOn ℂ (fun b => P b x) B) → (∀ b ∈ B, Function.Injective (P b) ∧ DiscreteTopology (P b).range ∧ Submodule.span ℝ (Set.range (P b)) = ⊤ ∧ (Hm b).IsHermitian ∧ (∀ z : Fin g → ℂ, z ≠ 0 → 0 < (_root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm (Hm b) z z).re) ∧ ∀ x y, (_root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm (Hm b) (P b x) (P b y)).im = EF x y) → ∃ θ : (Fin m → ℂ) → (Fin g → ℂ) → ℂ, (∀ b ∈ B, θ b ≠ 0 ∧ Differentiable ℂ (θ b) ∧ ∀ x z, θ b (z + P b x) = χ x * Complex.exp (Real.pi * _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm (Hm b) z (P b x) + Real.pi / 2 * _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm (Hm b) (P b x) (P b x)) * θ b z) ∧ ∀ x, DifferentiableOn ℂ (fun b => Complex.exp (-(Real.pi / 2 / (N' : ℂ) ^ 2) * _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm (Hm b) (P b x) (P b x)) * θ b ((N' : ℂ)⁻¹ • P b x)) B := by
  intro La _ _ _ EF χ g m N' B P Hm hN hbij hpm hχ hB hPd hlat
  classical
  by_cases hne : B.Nonempty
  swap
  · refine ⟨fun _ _ => 0, fun b hb => (hne ⟨b, hb⟩).elim, fun x => ?_⟩
    rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact differentiableOn_empty
  obtain ⟨b0, hb0⟩ := hne
  obtain ⟨hinj0, hdisc0, hspan0, hH0, -, hEF0⟩ := hlat b0 hb0
  have halt : EF.IsAlt := fun x => by
    have h := hEF0 x x
    have him : (_root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm (Hm b0) (P b0 x) (P b0 x)).im = 0 := by
      have hs := _root_.GlobalTheory.SiegelNormalForm.form_conj hH0 (P b0 x) (P b0 x)
      unfold _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm
      exact Complex.conj_eq_iff_im.mp hs
    rw [him] at h
    exact_mod_cast h.symm
  have hrank := finrank_eq_two_mul_of_discrete_spanning_embedding (P b0) hinj0 hdisc0 hspan0
  obtain ⟨bs, hbs⟩ := _root_.GlobalTheory.exists_isSymplecticBasis_of_finrank halt hbij hrank
  obtain ⟨a, c, hac⟩ := exists_characteristics_eq_canMult_of_semicharacter EF bs hbs halt χ hpm hχ
  set A : (Fin m → ℂ) → Matrix (Fin g) (Fin g) ℂ :=
    fun b => Matrix.of fun i j => P b (bs (Sum.inr j)) i with hAdef
  set F : (Fin m → ℂ) → Matrix (Fin g) (Fin g) ℂ :=
    fun b => Matrix.of fun i j => P b (bs (Sum.inl j)) i with hFdef
  set τ : (Fin m → ℂ) → Matrix (Fin g) (Fin g) ℂ := fun b => (A b)⁻¹ * F b with hτdef
  have hnf : ∀ b ∈ B, IsUnit (A b).det ∧ (τ b).IsSymm ∧ ((τ b).map Complex.im).PosDef ∧
      ∀ z w, _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm (Hm b) z w =
        _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm (_root_.GlobalTheory.CanTh.imInv (τ b)) ((A b)⁻¹ *ᵥ z) ((A b)⁻¹ *ᵥ w) := by
    intro b hb
    obtain ⟨-, -, -, hH, hpos, hEF⟩ := hlat b hb
    refine _root_.GlobalTheory.HolTheta.normal_form (Hm b) (fun j => P b (bs (Sum.inr j)))
      (fun j => P b (bs (Sum.inl j))) hH hpos ?_ ?_ ?_ rfl rfl
    · intro j k; rw [hEF, hbs.right_right]; simp
    · intro j k; rw [hEF, hbs.left_left]; simp
    · intro j k
      rw [hEF, hbs.right_left halt, Matrix.one_apply]
      split_ifs <;> simp
  have hsumP : ∀ b x, P b x = A b *ᵥ (fun i => (bs.repr x (Sum.inr i) : ℂ)) +
      F b *ᵥ (fun i => (bs.repr x (Sum.inl i) : ℂ)) := by
    intro b x
    conv_lhs => rw [← bs.sum_repr x]
    rw [map_sum, Fintype.sum_sum_type, add_comm]
    ext i
    simp [Matrix.mulVec, dotProduct, A, F, Finset.sum_apply, mul_comm]
  have hlat_pt : ∀ b ∈ B, ∀ x, (A b)⁻¹ *ᵥ P b x = (fun i => (bs.repr x (Sum.inr i) : ℂ)) +
      τ b *ᵥ (fun i => (bs.repr x (Sum.inl i) : ℂ)) := by
    intro b hb x
    have hu := (hnf b hb).1
    rw [hsumP, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu,
      Matrix.one_mulVec, Matrix.mulVec_mulVec]
  refine ⟨fun b z => _root_.GlobalTheory.CanTh.canTh (τ b) a c ((A b)⁻¹ *ᵥ z), ?_, ?_⟩
  · intro b hb
    obtain ⟨hu, hs, hpd, hform⟩ := hnf b hb
    refine ⟨?_, (_root_.GlobalTheory.CanTh.differentiable_canTh hpd a c).comp
      (differentiable_matrix_mulVec _), fun x z => ?_⟩
    · intro h
      apply _root_.GlobalTheory.CanTh.canTh_ne_zero hs hpd a c
      funext ζ
      have := congrFun h (A b *ᵥ ζ)
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu] using this
    · show _root_.GlobalTheory.CanTh.canTh (τ b) a c ((A b)⁻¹ *ᵥ (z + P b x)) = _
      rw [Matrix.mulVec_add, hlat_pt b hb x, _root_.GlobalTheory.CanTh.canTh_add_period hs hpd a c
        _ _ rfl, hac x, hform z, hform (P b x), hlat_pt b hb x]
  · intro x
    set a' : Fin g → ℝ := fun i => (bs.repr x (Sum.inl i) : ℝ) / N' with ha'
    set b' : Fin g → ℝ := fun i => (bs.repr x (Sum.inr i) : ℝ) / N' with hb'
    have hNc : (N' : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have hAd : ∀ i j, DifferentiableOn ℂ (fun b => A b i j) B := fun i j =>
      differentiableOn_pi.1 (hPd (bs (Sum.inr j))) i
    have hFd : ∀ i j, DifferentiableOn ℂ (fun b => F b i j) B := fun i j =>
      differentiableOn_pi.1 (hPd (bs (Sum.inl j))) i
    have hinvd := _root_.GlobalTheory.RiemannRel.differentiableOn_left_inverse A (fun b => (A b)⁻¹) hAd
      (fun b hb => Matrix.nonsing_inv_mul _ (hnf b hb).1)
    have hτd : ∀ i j, DifferentiableOn ℂ (fun b => τ b i j) B := by
      intro i j
      simp only [hτdef, Matrix.mul_apply]
      exact DifferentiableOn.fun_sum fun l _ => (hinvd i l).mul (hFd l j)
    have hdom : ∀ b ∈ B, τ b ∈ _root_.ReciprocityTheory.PTheta.ThetaDomain (Fin g) := fun b hb =>
      _root_.GlobalTheory.CanTh.mem_thetaDomain (hnf b hb).2.2.1
    refine (DifferentiableOn.const_mul (_root_.GlobalTheory.CanTh.differentiableOn_thetaChar hτd
      (differentiableOn_const 0) hdom (a + a') (c + b'))
      (_root_.GlobalTheory.CanTh.translConst c a' b')).congr fun b hb => ?_
    obtain ⟨hu, hs, hpd, hform⟩ := hnf b hb
    set l := (fun i => (bs.repr x (Sum.inr i) : ℂ)) + τ b *ᵥ (fun i => (bs.repr x (Sum.inl i) : ℂ))
      with hldef
    have hl : (A b)⁻¹ *ᵥ P b x = l := hlat_pt b hb x
    have e1 : (fun i => ((a' i : ℝ) : ℂ)) = (N' : ℂ)⁻¹ • fun i => (bs.repr x (Sum.inl i) : ℂ) := by
      ext i; simp [ha', div_eq_inv_mul]
    have e2 : (fun i => ((b' i : ℝ) : ℂ)) = (N' : ℂ)⁻¹ • fun i => (bs.repr x (Sum.inr i) : ℂ) := by
      ext i; simp [hb', div_eq_inv_mul]
    have hy : (N' : ℂ)⁻¹ • l = (fun i => ((b' i : ℝ) : ℂ)) + τ b *ᵥ fun i => ((a' i : ℝ) : ℂ) := by
      rw [e1, e2, Matrix.mulVec_smul, hldef, smul_add]
    have ht := _root_.GlobalTheory.CanTh.canTh_translate hs hpd a c a' b' hy 0
    set M := _root_.GlobalTheory.CanTh.imInv (τ b)
    have hzero : _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm M 0 ((N' : ℂ)⁻¹ • l) = 0 := by unfold _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm; simp
    have hscal : _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm M ((N' : ℂ)⁻¹ • l) ((N' : ℂ)⁻¹ • l) = ((N' : ℂ)⁻¹) ^ 2 * _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm M l l := by
      unfold _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm
      simp [smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, star_smul]
      ring
    have htheta0 : _root_.GlobalTheory.CanTh.canTh (τ b) (a + a') (c + b') 0 =
        _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.thetaChar (τ b) (fun i => ((a + a') i : ℂ)) (fun i => ((c + b') i : ℂ)) 0 := by
      unfold _root_.GlobalTheory.CanTh.canTh; simp
    rw [zero_add, hzero, hscal] at ht
    show Complex.exp (-(Real.pi / 2 / (N' : ℂ) ^ 2) * _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm (Hm b) (P b x) (P b x)) *
      _root_.GlobalTheory.CanTh.canTh (τ b) a c ((A b)⁻¹ *ᵥ ((N' : ℂ)⁻¹ • P b x)) = _
    rw [Matrix.mulVec_smul, hl, hform, hl, ← htheta0, ← ht]
    congr 2
    field_simp
    ring
end _root_.GlobalTheory.HolTheta
end GlobalTheory.HolTheta
