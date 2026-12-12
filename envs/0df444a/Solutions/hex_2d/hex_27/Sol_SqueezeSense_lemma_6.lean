-- Prove2me | solution 1 for SqueezeSense.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-11T23:38:06.370317+00:00
-- url     : https://prove2.me/submissions/b6d74b0c-ec43-4825-bb86-1d74be95b5f6

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_b0.hex_c0.Def_SqueezeSense_GaussProtocol

/-!
# Lemma 6 (reduction via convolution) -- self-contained solution

For positive semidefinite `V ≤ W` (Loewner order) there is a Markov kernel `κ` on `ℝⁿ`, not
depending on the mean `m`, with `(N[m, V]).bind κ = N[m, W]` for every `m`.

`κ` is the shift kernel `x ↦ N[x, W - V]`, built as `Kernel.id ×ₖ Kernel.const _ (N[0, W - V])`
pushed forward by addition, so no Loewner square root is needed.  The measure identity is reduced
to convolution (`bind_map_add_eq_conv`), and that to characteristic functions
(`charFun_conv`, `charFun_multivariateGaussian`, `Measure.ext_of_charFun`).

This file imports only Mathlib and the platform definitions; `theorem solution` at the end has the
platform's statement verbatim.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped MeasureTheory ENNReal

namespace SqueezeSense
noncomputable section

variable {n : ℕ}

/-- Translating the mean of a multivariate Gaussian is pushing forward along a translation. -/
lemma multivariateGaussian_add_eq_map (m : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) :
    multivariateGaussian m S = (multivariateGaussian 0 S).map (fun y => m + y) := by
  simp only [multivariateGaussian]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp

/-- Binding a measure with the `y ↦ x + y` shift kernel is convolution with `ρ`. -/
lemma bind_map_add_eq_conv (μ ρ : Measure (EuclideanSpace ℝ (Fin n))) [SFinite ρ]
    (h : AEMeasurable (fun x => ρ.map (fun y => x + y)) μ) :
    μ.bind (fun x => ρ.map (fun y => x + y)) = Measure.conv μ ρ := by
  ext s hs
  rw [Measure.bind_apply hs h]
  have hmap : ∀ x, (ρ.map (fun y => x + y)) s = ρ {y | x + y ∈ s} := by
    intro x
    rw [Measure.map_apply (by fun_prop) hs]
    rfl
  simp only [hmap]
  have hR : Measure.conv μ ρ s = ∫⁻ x, ρ {y | x + y ∈ s} ∂μ := by
    have hid : Measure.conv μ ρ s =
        ∫⁻ z, s.indicator (fun _ => (1 : ℝ≥0∞)) z ∂(Measure.conv μ ρ) := by
      rw [lintegral_indicator_const hs (1 : ℝ≥0∞), one_mul]
    rw [hid, Measure.lintegral_conv (μ := μ) (ν := ρ)
      (f := s.indicator (fun _ => (1 : ℝ≥0∞))) (measurable_const.indicator hs)]
    refine lintegral_congr fun x => ?_
    have hid2 : ∫⁻ y, {y | x + y ∈ s}.indicator (fun _ => (1 : ℝ≥0∞)) y ∂ρ
        = ρ {y | x + y ∈ s} := by
      rw [lintegral_indicator_const (s := {y | x + y ∈ s})
        (hs.preimage (by fun_prop : Measurable fun y => x + y)) (1 : ℝ≥0∞), one_mul]
    rw [← hid2]
    exact lintegral_congr fun y => by simp [Set.indicator]
  rw [hR]

/-- The shift kernel `x ↦ N[x, S]`, as the product of the identity and the constant kernel
`N[0, S]` pushed forward by addition. -/
def gaussShiftKernel (S : Matrix (Fin n) (Fin n) ℝ) :
    Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
  Kernel.map (Kernel.prod (Kernel.id) (Kernel.const _ (multivariateGaussian 0 S)))
    (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => p.1 + p.2)

lemma gaussShiftKernel_apply (S : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gaussShiftKernel S x = (multivariateGaussian 0 S).map (fun y => x + y) := by
  rw [gaussShiftKernel,
    Kernel.map_apply _ (by fun_prop : Measurable fun p : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) => p.1 + p.2),
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

lemma gaussShiftKernel_apply' (S : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gaussShiftKernel S x = multivariateGaussian x S := by
  rw [gaussShiftKernel_apply, ← multivariateGaussian_add_eq_map x S]

/-- Lemma 6 (reduction via convolution): for positive semidefinite `V ≤ W` (Loewner order) there
is a Markov kernel `κ` on `ℝⁿ`, not depending on the mean `m`, that maps a sample of `N[m, V]` to a
sample of `N[m, W]`, for every `m`. -/
theorem lemma_6 {n : ℕ} (V W : Matrix (Fin n) (Fin n) ℝ) (hV : V.PosSemidef) (hW : W.PosSemidef)
    (hVW : (W - V).PosSemidef) :
    ∃ κ : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)),
      ProbabilityTheory.IsMarkovKernel κ ∧
        ∀ m : EuclideanSpace ℝ (Fin n), (multivariateGaussian m V).bind κ = multivariateGaussian m W := by
  classical
  refine ⟨gaussShiftKernel (W - V), ⟨fun x => ?_⟩, fun m => ?_⟩
  · rw [gaussShiftKernel_apply']
    infer_instance
  · have hκ : ∀ x, gaussShiftKernel (W - V) x =
        (multivariateGaussian 0 (W - V)).map (fun y => x + y) := gaussShiftKernel_apply (W - V)
    have hae : AEMeasurable
        (fun x => (multivariateGaussian 0 (W - V)).map (fun y => x + y))
        (multivariateGaussian m V) := by
      rw [show (fun x => (multivariateGaussian 0 (W - V)).map (fun y => x + y))
          = ⇑(gaussShiftKernel (W - V)) from (funext hκ).symm]
      exact Kernel.aemeasurable _
    rw [show ((gaussShiftKernel (W - V)) : EuclideanSpace ℝ (Fin n) → Measure (EuclideanSpace ℝ (Fin n)))
        = fun x => (multivariateGaussian 0 (W - V)).map (fun y => x + y) from funext hκ,
      bind_map_add_eq_conv _ _ hae]
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_conv, charFun_multivariateGaussian hV, charFun_multivariateGaussian hVW,
      charFun_multivariateGaussian hW]
    rw [← Complex.exp_add]
    congr 1
    have h0 : (inner ℝ t (0 : EuclideanSpace ℝ (Fin n)) : ℝ) = 0 := by simp
    have hVW' : ((t.ofLp ⬝ᵥ V.mulVec t.ofLp : ℝ) + t.ofLp ⬝ᵥ (W - V).mulVec t.ofLp)
        = t.ofLp ⬝ᵥ W.mulVec t.ofLp := by
      rw [Matrix.sub_mulVec, dotProduct_sub]
      ring
    have hsplit : ((t.ofLp ⬝ᵥ (W - V).mulVec t.ofLp : ℝ) : ℂ)
        = ((t.ofLp ⬝ᵥ W.mulVec t.ofLp : ℝ) : ℂ)
          - ((t.ofLp ⬝ᵥ V.mulVec t.ofLp : ℝ) : ℂ) := by
      rw [← hVW']
      push_cast
      ring
    push_cast
    rw [h0, hsplit]
    simp only [Complex.ofReal_zero, zero_mul]
    ring

end
end SqueezeSense

open MeasureTheory ProbabilityTheory Filter Topology

/-- Lemma 6 (reduction via convolution): for positive semidefinite `V ≤ W` (Loewner order) there
is a Markov kernel `κ` on `ℝⁿ`, not depending on the mean `m`, that maps a sample of `N[m, V]` to a
sample of `N[m, W]`, for every `m`. -/
theorem solution {n : ℕ} (V W : Matrix (Fin n) (Fin n) ℝ) (hV : V.PosSemidef) (hW : W.PosSemidef)
    (hVW : (W - V).PosSemidef) :
    ∃ κ : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)),
      ProbabilityTheory.IsMarkovKernel κ ∧
        ∀ m : EuclideanSpace ℝ (Fin n), (multivariateGaussian m V).bind κ = multivariateGaussian m W :=
  SqueezeSense.lemma_6 V W hV hW hVW

#print axioms solution
