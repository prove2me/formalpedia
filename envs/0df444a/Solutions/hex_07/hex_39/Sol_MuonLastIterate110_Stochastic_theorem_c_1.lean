-- Prove2me | solution 1 for MuonLastIterate110.Stochastic.theorem_c_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:42:27.382129+00:00
-- url     : https://prove2.me/submissions/6c284127-39ea-45ed-9117-1e338ff2c73f

import Mathlib
import Definitions.hex_af.hex_fd.Def_MuonLastIterate110_Stochastic_Muon
import Theorems.hex_31.hex_44.Thm_MuonLastIterate110_Stochastic_pathwise_energy
import Theorems.hex_6c.hex_99.Thm_MuonLastIterate110_Stochastic_ae_summable_of_lintegral
import Theorems.hex_36.hex_54.Thm_MuonLastIterate110_Stochastic_lemma_c_3
import Theorems.hex_17.hex_4a.Thm_MuonLastIterate110_Stochastic_lemma_a_1

open Filter Topology MeasureTheory
open scoped ENNReal

namespace MuonLastIterate110.Stochastic.TC1Aux

theorem det_part {m n : ℕ} (S : Muon m n) (L Finf : ℝ) (hF : Assumption31 S.F L Finf)
    (hS : S.Admissible)
    (hdiv : Tendsto (fun T : ℕ => ∑ t ∈ Finset.Icc 1 T, S.η t) atTop atTop)
    (hsq : Summable (fun t : ℕ => S.η (t + 1) ^ 2)) (ζ : ℕ → Mat m n)
    (hr : Summable (fun t : ℕ => S.η (t + 1) * ‖S.r ζ (t + 1)‖)) :
    Tendsto (fun t => ‖S.g ζ t‖) atTop (𝓝 0) := by
  have hP := pathwise_energy S L Finf hF hS hsq ζ hr
  refine lemma_c_3 S.ε hS.2.1 (fun t => ‖S.g ζ t‖) S.η (fun t _ => norm_nonneg _)
    (fun t ht => (hS.2.2 t ht).1) hdiv hsq (L * |uJ S.J|)
    (mul_nonneg hF.2.1.le (abs_nonneg _)) hP.2.2.1 (fun t ht => ?_)
  have h := hP.2.1 t ht
  have hη := (hS.2.2 t ht).1.le
  have : L * uJ S.J * S.η t ≤ L * |uJ S.J| * S.η t :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self _) hF.2.1.le) hη
  exact h.trans this

end MuonLastIterate110.Stochastic.TC1Aux

open MuonLastIterate110.Stochastic MuonLastIterate110.Stochastic.TC1Aux in
theorem solution {m n : ℕ} (S : Muon m n) (L Finf : ℝ) (hF : Assumption31 S.F L Finf)
    (hS : S.Admissible)
    (hdiv : Tendsto (fun T : ℕ => ∑ t ∈ Finset.Icc 1 T, S.η t) atTop atTop)
    (hsq : Summable (fun t : ℕ => S.η (t + 1) ^ 2)) :
    (∀ ζ : ℕ → Mat m n,
        Summable (fun t : ℕ => S.η (t + 1) * ‖S.r ζ (t + 1)‖) →
        Tendsto (fun t => ‖S.g ζ t‖) atTop (𝓝 0)) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (ζ : ℕ → Ω → Mat m n), (∀ t, Measurable (ζ t)) →
        (∑' t : ℕ, ENNReal.ofReal (S.η (t + 1)) *
            ∫⁻ ω, ‖S.r (fun s => ζ s ω) (t + 1)‖ₑ ∂μ) ≠ ∞ →
        (∀ᵐ ω ∂μ, Tendsto (fun t => ‖S.g (fun s => ζ s ω) t‖) atTop (𝓝 0)) ∧
        Tendsto (fun t => ∫⁻ ω, ENNReal.ofReal (‖S.g (fun s => ζ s ω) t‖ ^ 2) ∂μ)
          atTop (𝓝 0)) := by
  refine ⟨fun ζ hr => det_part S L Finf hF hS hdiv hsq ζ hr, ?_⟩
  intro Ω _ μ _ ζ hζ hfin
  obtain ⟨hW, -, hg, hr, hsum⟩ := ae_summable_of_lintegral S L Finf hF hS μ ζ hζ
  obtain ⟨hint, hae⟩ := hsum hfin
  have hconv : ∀ᵐ ω ∂μ, Tendsto (fun t => ‖S.g (fun s => ζ s ω) t‖) atTop (𝓝 0) := by
    filter_upwards [hae] with ω hω
    exact det_part S L Finf hF hS hdiv hsq _ hω
  refine ⟨hconv, ?_⟩
  -- dominated convergence
  set Q : ℝ := ∑' t : ℕ, S.η (t + 1) ^ 2
  set c : ℝ := |ellJ S.J + uJ S.J|
  set A0 : ℝ := 2 * L * (|S.F S.W₁ - Finf| + L * uJ S.J ^ 2 / 2 * Q)
  have hL := hF.2.1
  have hQ : 0 ≤ Q := tsum_nonneg (fun t => sq_nonneg _)
  let bound : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal A0 + ENNReal.ofReal (2 * L * c) *
    ∑' t : ℕ, ENNReal.ofReal (S.η (t + 1)) * ‖S.r (fun s => ζ s ω) (t + 1)‖ₑ
  have hmeasT : Measurable (fun ω => ∑' t : ℕ, ENNReal.ofReal (S.η (t + 1)) *
      ‖S.r (fun s => ζ s ω) (t + 1)‖ₑ) :=
    Measurable.ennreal_tsum (fun t => ((hr (t + 1)).enorm).const_mul _)
  have hbound_int : ∫⁻ ω, bound ω ∂μ ≠ ∞ := by
    simp only [bound]
    rw [lintegral_add_left measurable_const, lintegral_const_mul _ hmeasT, lintegral_const]
    exact ENNReal.add_ne_top.2 ⟨by simp, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hint⟩
  have hdom : ∀ t : ℕ, ∀ᵐ ω ∂μ,
      ENNReal.ofReal (‖S.g (fun s => ζ s ω) t‖ ^ 2) ≤ bound ω := by
    intro t
    filter_upwards [hae] with ω hω
    have hP := pathwise_energy S L Finf hF hS hsq _ hω
    set A : ℝ := ∑' t : ℕ, S.η (t + 1) * ‖S.r (fun s => ζ s ω) (t + 1)‖
    have hA : 0 ≤ A := tsum_nonneg (fun t => mul_nonneg (hS.2.2 (t + 1) (by omega)).1.le
      (norm_nonneg _))
    have hAe : ENNReal.ofReal A = ∑' t : ℕ, ENNReal.ofReal (S.η (t + 1)) *
        ‖S.r (fun s => ζ s ω) (t + 1)‖ₑ := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun t => mul_nonneg (hS.2.2 (t + 1) (by omega)).1.le
        (norm_nonneg _)) hω]
      congr 1; funext t
      rw [ENNReal.ofReal_mul (hS.2.2 (t + 1) (by omega)).1.le, ofReal_norm]
    -- bound for index t' ≥ 1
    have key : ∀ t' : ℕ, 1 ≤ t' → ‖S.g (fun s => ζ s ω) t'‖ ^ 2 ≤ A0 + 2 * L * c * A := by
      intro t' ht'
      have h1 := lemma_a_1 S.F L Finf hF (S.W (fun s => ζ s ω) t')
      have h2 := hP.1 t' ht'
      have h3 : (ellJ S.J + uJ S.J) * A ≤ c * A := mul_le_mul_of_nonneg_right (le_abs_self _) hA
      have h4 : S.F S.W₁ - Finf ≤ |S.F S.W₁ - Finf| := le_abs_self _
      have h5 : 2 * L * (S.F (S.W (fun s => ζ s ω) t') - Finf) ≤
          2 * L * (|S.F S.W₁ - Finf| + L * uJ S.J ^ 2 / 2 * Q + c * A) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      unfold Muon.g
      simp only [A0]
      nlinarith
    have key' : ‖S.g (fun s => ζ s ω) t‖ ^ 2 ≤ A0 + 2 * L * c * A := by
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · subst h0
        have : S.g (fun s => ζ s ω) 0 = S.g (fun s => ζ s ω) 1 := rfl
        rw [this]; exact key 1 le_rfl
      · exact key t h0
    simp only [bound]
    rw [← hAe]
    calc ENNReal.ofReal (‖S.g (fun s => ζ s ω) t‖ ^ 2)
        ≤ ENNReal.ofReal (A0 + 2 * L * c * A) := ENNReal.ofReal_le_ofReal key'
      _ ≤ ENNReal.ofReal A0 + ENNReal.ofReal (2 * L * c * A) := ENNReal.ofReal_add_le
      _ = ENNReal.ofReal A0 + ENNReal.ofReal (2 * L * c) * ENNReal.ofReal A := by
          rw [ENNReal.ofReal_mul (p := 2 * L * c) (q := A) (by positivity)]
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun t => ENNReal.ofReal (‖S.g (fun s => ζ s ω) t‖ ^ 2))
      atTop (𝓝 0) := by
    filter_upwards [hconv] with ω hω
    have := ENNReal.tendsto_ofReal (hω.pow 2)
    simpa using this
  have := tendsto_lintegral_of_dominated_convergence bound
    (fun t => (((hg t).norm.pow_const 2).ennreal_ofReal)) hdom hbound_int hlim
  simpa using this
