-- Prove2me | solution 1 for Auto.aux_whitney_phiJProperties
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:13:55.404907+00:00
-- url     : https://prove2.me/submissions/4f849cde-0b28-4410-b697-c8687656f966

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_6e.hex_4a.Thm_Auto_phiJProperties


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution
    (phi0 phi1 : SchwartzMap ℝ ℝ) (hpair : uniPair phi0 phi1)
    (Psi : WhitneyKernelData) :
    ∃ psi : SchwartzMap ℝ ℝ,
      (∀ xi : ℝ,
        FourierTransform.fourier (fun x : ℝ ↦ (psi x : ℂ)) xi ^ 2 =
          2 * (FourierTransform.fourier (fun x : ℝ ↦ (phi0 x : ℂ))
            ((2 : ℝ) ^ (-5 : ℤ) * xi) -
            FourierTransform.fourier (fun x : ℝ ↦ (phi1 x : ℂ))
              ((2 : ℝ) ^ (5 : ℤ) * xi)) ^ 2 -
            FourierTransform.fourier
              (fun x : EuclideanSpace ℝ (Fin 2) ↦ (Psi.kernel_schwartz x : ℂ))
              (WithLp.toLp 2 ![xi, -xi])) ∧
      (∀ x : ℝ, psi (-x) = psi x) ∧
      Function.support (FourierTransform.fourier (fun x : ℝ ↦ (psi x : ℂ))) ⊆
        aux_annulusOne 1 ((2 : ℝ) ^ 6) ∧
      (∀ m : ℕ, m < 3 → ∀ xi : ℝ,
        ‖iteratedDeriv m
          (FourierTransform.fourier (fun x : ℝ ↦ (psi x : ℂ))) xi‖ ≤
            C_phiJProperties) := by
  have hnonzero : Psi.kernel_schwartz ≠ 0 := by
    intro hzero
    apply Psi.kernel_nonzero
    funext v
    have h : Psi.kernel_schwartz (WithLp.toLp 2 ![v.1, v.2]) = 0 := by
      rw [hzero]
      rfl
    rw [Psi.kernel_schwartz_eq] at h
    simpa using h
  have hsym : ∀ u : EuclideanSpace ℝ (Fin 2),
      Psi.kernel_schwartz u = Psi.kernel_schwartz (WithLp.toLp 2 ![u 1, u 0]) := by
    intro u
    rw [Psi.kernel_schwartz_eq, Psi.kernel_schwartz_eq]
    simpa using Psi.symmetric (u 0, u 1)
  have hpos : ∀ g : ℝ → ℝ, aux_bounded g →
      0 ≤ ∫ u : EuclideanSpace ℝ (Fin 2),
        g (u 0) * g (u 1) * Psi.kernel_schwartz u := by
    intro g hg
    let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ (ℝ × ℝ) :=
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
    have he : MeasurePreserving e volume volume :=
      (PiLp.volume_preserving_toLp (Fin 2)).symm.trans
        (MeasureTheory.volume_preserving_finTwoArrow ℝ)
    let G : ℝ × ℝ → ℝ := fun v => g v.1 * g v.2 * Psi.kernel v
    have hG : (fun u : EuclideanSpace ℝ (Fin 2) =>
        g (u 0) * g (u 1) * Psi.kernel_schwartz u) = G ∘ e := by
      funext u
      dsimp [G, e]
      rw [Psi.kernel_schwartz_eq]
      simp [MeasurableEquiv.finTwoArrow_apply]
    rw [hG]
    exact (he.integral_comp' G).symm ▸ Psi.positive g hg
  have hsupp : Function.support
      (FourierTransform.fourier (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (Psi.kernel_schwartz x : ℂ))) ⊆
        aux_productSet (aux_annulusOne 1 ((2 : ℝ) ^ 3)) := by
    intro x hx
    have hx' : x ∈ Function.support (aux_planeFourier Psi.kernel) := by
      simpa [aux_planeFourier, Psi.kernel_schwartz_eq] using hx
    simpa [aux_productSet] using Psi.fourier_support hx'
  have hderiv : ∀ m : ℕ, m < 3 → ∀ xi : ℝ,
      ‖iteratedDeriv m
        (fun z : ℝ ↦ FourierTransform.fourier
          (fun x : EuclideanSpace ℝ (Fin 2) ↦ (Psi.kernel_schwartz x : ℂ))
          (WithLp.toLp 2 ![z, -z])) xi‖ ≤ 1 := by
    simpa [aux_planeFourier, Psi.kernel_schwartz_eq] using Psi.diagonal_derivative
  exact phiJProperties phi0 phi1 hpair Psi.kernel_schwartz hnonzero hsym hpos hsupp hderiv
end Auto
