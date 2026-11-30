-- Prove2me | solution 1 for EfronSteinApp.variance_rademacherSum_efronStein
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:22:56.368621+00:00
-- url     : https://prove2.me/submissions/af48f479-e209-4eed-816f-22f1fe17d274

import Definitions.hex_13.hex_cd.Def_SLT_GaussianPoincare_RademacherApprox
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Normed.Group.Bounded
import Definitions.hex_99.hex_42.Def_SLT_GaussianPoincare_EfronSteinApp
import Theorems.hex_9d.hex_4f.Thm_EfronSteinApp_CompactlySupportedSmooth_continuous
import Theorems.hex_b0.hex_89.Thm_EfronSteinApp_CompactlySupportedSmooth_bounded
import Theorems.hex_9c.hex_0c.Thm_EfronSteinApp_integrable_sq_of_bounded
import Theorems.hex_0d.hex_c8.Thm_EfronSteinApp_compactlySupported_smooth_memLp2
import Theorems.hex_76.hex_4c.Thm_EfronSteinApp_measurable_rademacherSumProd
import Theorems.hex_ff.hex_d3.Thm_EfronSteinApp_aestronglyMeasurable_rademacherSumProd
import Theorems.hex_f2.hex_ba.Thm_EfronSteinApp_coord_values_ae
import Theorems.hex_9a.hex_1e.Thm_efronStein


set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal Topology
open EfronSteinApp
open RademacherApprox
variable (n : ℕ)
variable [NeZero n]
namespace EfronSteinApp
theorem _root_.solution (f : ℝ → ℝ) (hf : CompactlySupportedSmooth f) :
    variance (fun x : RademacherSpace n => f (rademacherSumProd n x)) (rademacherProductMeasure n) ≤
    (n : ℝ) / 4 * ∫ x, (f (aPlusProd n 0 x) - f (aMinusProd n 0 x))^2 ∂(rademacherProductMeasure n) := by
  -- For n = 0, we have a contradiction with NeZero n
  by_cases hn0 : n = 0
  · exact absurd hn0 (NeZero.ne n)
  -- Setup: the composition f ∘ S_n is in MemLp 2
  have hmemLp : MemLp (fun x => f (rademacherSumProd n x)) 2 (rademacherProductMeasure n) :=
    compactlySupported_smooth_memLp2 hf (aestronglyMeasurable_rademacherSumProd n)
  -- Get boundedness of f
  obtain ⟨C, hC⟩ := hf.bounded
  -- Apply Efron-Stein inequality
  have hES := @efronStein n ℝ _ (fun _ => rademacherMeasure)
    (fun _ => isProbabilityMeasure_rademacherMeasure)
    (fun x => f (rademacherSumProd n x))
  -- Need to show that the composition is MemLp 2 on the product measure
  have hμeq : Measure.pi (fun _ : Fin n => rademacherMeasure) = rademacherProductMeasure n := rfl
  rw [hμeq] at hES
  specialize hES hmemLp
  -- The Efron-Stein bound is:
  -- Var(f(S_n)) ≤ ∑ᵢ E[(f(S_n) - E^{(i)}[f(S_n)])²]
  -- We need to relate this to E[(f(a⁺) - f(a⁻))²]
  -- Key: (f(S_n) - E^{(i)}[f(S_n)])² = (1/4)(f(a⁺) - f(a⁻))² a.s.
  calc variance (fun x => f (rademacherSumProd n x)) (rademacherProductMeasure n)
      ≤ ∑ i : Fin n, ∫ x, (f (rademacherSumProd n x) -
          condExpExceptCoord (μs := fun _ => rademacherMeasure) i
            (fun x => f (rademacherSumProd n x)) x)^2 ∂(rademacherProductMeasure n) := hES
    _ ≤ ∑ i : Fin n, (1/4 : ℝ) * ∫ x, (f (aPlusProd n i x) - f (aMinusProd n i x))^2
          ∂(rademacherProductMeasure n) := by
        apply Finset.sum_le_sum
        intro i _
        -- The key bound: using the fact that (Z - E^{(i)}Z)² ≤ (1/4)(f(a⁺) - f(a⁻))² a.s.
        -- This requires relating condExpExceptCoord to our ZPlus/ZMinus
        have hint1 : Integrable (fun x => (f (rademacherSumProd n x) -
            condExpExceptCoord (μs := fun _ => rademacherMeasure) i
              (fun x => f (rademacherSumProd n x)) x)^2) (rademacherProductMeasure n) := by
          -- The difference is bounded by 2C (both f(S_n) and E^{(i)}f(S_n) are bounded by C)
          -- so the square is bounded by 4C²
          apply integrable_sq_of_bounded (C := 2 * C)
          · apply AEStronglyMeasurable.sub
            · exact hf.continuous.aestronglyMeasurable.comp_aemeasurable
                (measurable_rademacherSumProd n).aemeasurable
            · -- The condExpExceptCoord is measurable because rademacherMeasure is discrete
              -- condExpExceptCoord i g x = (1/2) g(update x i 1) + (1/2) g(update x i (-1))
              have hmeas1 : AEStronglyMeasurable
                  (fun x => f (rademacherSumProd n (Function.update x i 1)))
                  (rademacherProductMeasure n) :=
                hf.continuous.aestronglyMeasurable.comp_aemeasurable
                  ((measurable_rademacherSumProd n).comp (measurable_update_left)).aemeasurable
              have hmeas2 : AEStronglyMeasurable
                  (fun x => f (rademacherSumProd n (Function.update x i (-1))))
                  (rademacherProductMeasure n) :=
                hf.continuous.aestronglyMeasurable.comp_aemeasurable
                  ((measurable_rademacherSumProd n).comp (measurable_update_left)).aemeasurable
              -- The integral equals (1/2) * f(update x i 1) + (1/2) * f(update x i (-1))
              -- which is a linear combination of measurable functions
              have hmeas_sum : AEStronglyMeasurable
                  (fun x => (1/2 : ℝ) • f (rademacherSumProd n (Function.update x i 1)) +
                            (1/2 : ℝ) • f (rademacherSumProd n (Function.update x i (-1))))
                  (rademacherProductMeasure n) :=
                AEStronglyMeasurable.add (hmeas1.const_smul (1/2 : ℝ)) (hmeas2.const_smul (1/2 : ℝ))
              apply hmeas_sum.congr
              filter_upwards with x
              unfold condExpExceptCoord rademacherMeasure
              rw [integral_add_measure, integral_smul_measure, integral_smul_measure,
                  integral_dirac, integral_dirac]
              · simp only [smul_eq_mul, one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
                ring
              · exact Integrable.smul_measure (integrable_dirac (by simp : ‖_‖ₑ < ⊤)) (by simp)
              · exact Integrable.smul_measure (integrable_dirac (by simp : ‖_‖ₑ < ⊤)) (by simp)
          · linarith [hC 0, norm_nonneg (f 0)]
          · filter_upwards with x
            calc ‖f (rademacherSumProd n x) -
                   condExpExceptCoord (μs := fun _ => rademacherMeasure) i
                     (fun x => f (rademacherSumProd n x)) x‖
                ≤ ‖f (rademacherSumProd n x)‖ +
                  ‖condExpExceptCoord (μs := fun _ => rademacherMeasure) i
                     (fun x => f (rademacherSumProd n x)) x‖ := norm_sub_le _ _
              _ ≤ C + C := by
                  apply add_le_add (hC _)
                  unfold condExpExceptCoord
                  rw [Real.norm_eq_abs]
                  -- Need: |∫ f(S_n(update x i y)) dμ(y)| ≤ C
                  calc |∫ y, f (rademacherSumProd n (Function.update x i y)) ∂rademacherMeasure|
                      ≤ ∫ y, |f (rademacherSumProd n (Function.update x i y))| ∂rademacherMeasure :=
                        abs_integral_le_integral_abs
                    _ ≤ ∫ _y, C ∂rademacherMeasure := by
                        apply integral_mono_of_nonneg
                        · filter_upwards with y; exact abs_nonneg _
                        · exact integrable_const C
                        · filter_upwards with y
                          exact (Real.norm_eq_abs _).symm ▸ hC _
                    _ = C := by simp [integral_const]
              _ = 2 * C := by ring
        have hint2 : Integrable (fun x => (f (aPlusProd n i x) - f (aMinusProd n i x))^2)
            (rademacherProductMeasure n) := by
          -- Both f(a⁺) and f(a⁻) are bounded by C, so their difference is bounded by 2C
          apply integrable_sq_of_bounded (C := 2 * C)
          · apply AEStronglyMeasurable.sub
            · exact hf.continuous.aestronglyMeasurable.comp_aemeasurable
                ((measurable_rademacherSumProd n).add
                  ((measurable_const.sub (measurable_pi_apply i)).div measurable_const)).aemeasurable
            · exact hf.continuous.aestronglyMeasurable.comp_aemeasurable
                ((measurable_rademacherSumProd n).sub
                  ((measurable_const.add (measurable_pi_apply i)).div measurable_const)).aemeasurable
          · linarith [hC 0, norm_nonneg (f 0)]
          · filter_upwards with x
            calc ‖f (aPlusProd n i x) - f (aMinusProd n i x)‖
                ≤ ‖f (aPlusProd n i x)‖ + ‖f (aMinusProd n i x)‖ := norm_sub_le _ _
              _ ≤ C + C := add_le_add (hC _) (hC _)
              _ = 2 * C := by ring
        rw [← MeasureTheory.integral_const_mul]
        apply integral_mono_ae hint1 (hint2.const_mul (1/4 : ℝ))
        -- Show pointwise bound a.s.
        filter_upwards [coord_values_ae n i] with x hx
        -- Compute condExpExceptCoord
        have hcond : condExpExceptCoord (μs := fun _ => rademacherMeasure) i
            (fun x => f (rademacherSumProd n x)) x =
            (1/2) * f (rademacherSumProd n (Function.update x i 1)) +
            (1/2) * f (rademacherSumProd n (Function.update x i (-1))) := by
          unfold condExpExceptCoord rademacherMeasure
          rw [integral_add_measure, integral_smul_measure, integral_smul_measure]
          · rw [integral_dirac, integral_dirac]
            simp only [smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
            ring
          · exact Integrable.smul_measure (integrable_dirac (by simp : ‖_‖ₑ < ⊤)) (by simp)
          · exact Integrable.smul_measure (integrable_dirac (by simp : ‖_‖ₑ < ⊤)) (by simp)
        -- The key: relate S_n(update x i y) to a⁺, a⁻
        have hupdate_1 : rademacherSumProd n (Function.update x i 1) =
            rademacherSumProd n x + (1 - x i) / Real.sqrt n := by
          unfold rademacherSumProd
          rw [Finset.sum_update_of_mem (Finset.mem_univ i)]
          have hsum : ∑ x_1 ∈ Finset.univ \ {i}, x x_1 = (∑ j, x j) - x i := by
            simp only [Finset.sdiff_singleton_eq_erase]
            exact Finset.sum_erase_eq_sub (f := x) (Finset.mem_univ i)
          rw [hsum]
          field_simp
          ring
        have hupdate_neg1 : rademacherSumProd n (Function.update x i (-1)) =
            rademacherSumProd n x - (1 + x i) / Real.sqrt n := by
          unfold rademacherSumProd
          rw [Finset.sum_update_of_mem (Finset.mem_univ i)]
          have hsum : ∑ x_1 ∈ Finset.univ \ {i}, x x_1 = (∑ j, x j) - x i := by
            simp only [Finset.sdiff_singleton_eq_erase]
            exact Finset.sum_erase_eq_sub (f := x) (Finset.mem_univ i)
          rw [hsum]
          field_simp
          ring
        -- So f(update x i 1) = f(a⁺) and f(update x i (-1)) = f(a⁻)
        have hf1 : f (rademacherSumProd n (Function.update x i 1)) = f (aPlusProd n i x) := by
          unfold aPlusProd; rw [hupdate_1]
        have hfneg1 : f (rademacherSumProd n (Function.update x i (-1))) = f (aMinusProd n i x) := by
          unfold aMinusProd; rw [hupdate_neg1]
        rw [hcond, hf1, hfneg1]
        -- Now the computation depends on whether x i = 1 or x i = -1
        -- The key identity: (a - (1/2 * b + 1/2 * c))² = 1/4 * (b - c)² when a = b or a = c
        rcases hx with hpos | hneg
        · -- x i = 1: f(S_n) = f(a⁺) (since a⁺ = S_n when x i = 1)
          have ha_eq : f (aPlusProd n i x) = f (rademacherSumProd n x) := by
            congr 1; unfold aPlusProd; simp [hpos]
          rw [ha_eq]
          -- LHS = (f(S_n) - (1/2 * f(S_n) + 1/2 * f(a⁻)))² = (1/2 * (f(S_n) - f(a⁻)))² = 1/4 * (f(S_n) - f(a⁻))²
          ring_nf
          exact le_refl _
        · -- x i = -1: f(S_n) = f(a⁻) (since a⁻ = S_n when x i = -1)
          have ha_eq : f (aMinusProd n i x) = f (rademacherSumProd n x) := by
            congr 1; unfold aMinusProd; simp [hneg]
          rw [ha_eq]
          -- LHS = (f(S_n) - (1/2 * f(a⁺) + 1/2 * f(S_n)))² = (1/2 * (f(S_n) - f(a⁺)))² = 1/4 * (f(a⁺) - f(S_n))²
          ring_nf
          exact le_refl _
    _ = (n : ℝ) / 4 * ∫ x, (f (aPlusProd n 0 x) - f (aMinusProd n 0 x))^2
          ∂(rademacherProductMeasure n) := by
        -- By symmetry, all n terms are equal since the Rademacher variables are i.i.d.
        -- ∑ᵢ (1/4) * E[...] = n * (1/4) * E[term at i=0] = (n/4) * E[...]
        -- The integral ∫ (f(a⁺ᵢ(x)) - f(a⁻ᵢ(x)))² dμ(x) is the same for all i
        have hall_eq : ∀ i ∈ Finset.univ, (1/4 : ℝ) * ∫ x, (f (aPlusProd n i x) - f (aMinusProd n i x))^2
            ∂(rademacherProductMeasure n) =
          (1/4 : ℝ) * ∫ x, (f (aPlusProd n 0 x) - f (aMinusProd n 0 x))^2
            ∂(rademacherProductMeasure n) := by
          intro i _
          -- By exchangeability of i.i.d. Rademacher variables
          -- The swap permutation σ swaps coordinates 0 and i
          let σ : Equiv.Perm (Fin n) := Equiv.swap 0 i
          -- The coordinate swap using MeasurableEquiv.piCongrLeft
          let swapEquiv := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ
          -- Key lemma: σ.symm = σ (swap is self-inverse)
          have hσ_symm : σ.symm = σ := Equiv.symm_swap 0 i
          -- Key lemma: σ i = 0
          have hσ_i : σ i = 0 := Equiv.swap_apply_right 0 i
          -- Key: rademacherSumProd is invariant under coordinate permutation
          have hsum_inv : ∀ x, rademacherSumProd n (swapEquiv x) = rademacherSumProd n x := by
            intro x
            unfold rademacherSumProd
            rw [MeasurableEquiv.coe_piCongrLeft]
            simp only [Equiv.piCongrLeft_apply_eq_cast, hσ_symm, cast_eq]
            rw [← Finset.sum_equiv σ (g := fun j => x j)]
            · simp only [Finset.mem_univ, implies_true]
            · intro j _; rfl
          -- Key: (swapEquiv x) i = x 0 (since σ.symm i = σ i = 0)
          have hswap_i : ∀ x, (swapEquiv x) i = x 0 := by
            intro x
            show (Equiv.piCongrLeft (fun _ => ℝ) σ) x i = x 0
            simp only [Equiv.piCongrLeft_apply_eq_cast, cast_eq, hσ_symm, hσ_i]
          -- Therefore: aPlusProd n i (swapEquiv x) = aPlusProd n 0 x
          have haPlus : ∀ x, aPlusProd n i (swapEquiv x) = aPlusProd n 0 x := by
            intro x
            unfold aPlusProd
            rw [hsum_inv, hswap_i]
          -- Similarly: aMinusProd n i (swapEquiv x) = aMinusProd n 0 x
          have haMinus : ∀ x, aMinusProd n i (swapEquiv x) = aMinusProd n 0 x := by
            intro x
            unfold aMinusProd
            rw [hsum_inv, hswap_i]
          -- The product measure is preserved under swapEquiv (same marginals)
          have hpreserves : MeasurePreserving swapEquiv (rademacherProductMeasure n)
              (rademacherProductMeasure n) := by
            unfold rademacherProductMeasure
            exact measurePreserving_piCongrLeft (fun _ => rademacherMeasure) σ
          -- Use measure preservation to equate integrals
          congr 1
          rw [← hpreserves.integral_comp']
          congr 1
          ext x
          rw [haPlus, haMinus]
        rw [Finset.sum_eq_card_nsmul hall_eq]
        simp only [Finset.card_univ, Fintype.card_fin]
        simp only [nsmul_eq_mul]
        ring
end EfronSteinApp
