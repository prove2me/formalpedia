-- Prove2me | solution 1 for GMCPBandit.Regret.random_sample_uniform_deviation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T09:16:48.971918+00:00
-- url     : https://prove2.me/submissions/8c91728e-0d0f-40e8-bbdb-d24f6b9f5109

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm
import Theorems.hex_d9.hex_92.Thm_GMCPBandit_Regret_l1_ball_net
import Theorems.hex_ba.hex_58.Thm_GMCPBandit_Regret_random_sample_concentration
import Theorems.hex_e0.hex_f0.Thm_GMCPBandit_Regret_integral_XR_eq

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret


end GMCPBandit.Regret

open GMCPBandit.Regret

universe u

theorem solution {d K : ℕ} (b η : ℝ) (hb : 0 ≤ b) (hη : 0 < η) :
    ∃ N : ℕ, ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝒳 : Set (Fin d → ℝ)) (PX : Measure (Fin d → ℝ)) (ν : Measure ℝ) (g : ℝ → ℝ → ℝ)
      (β : Fin K → Fin d → ℝ) (Rmax : ℝ) (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ)
      (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K),
      IsGLMFamily ν g Rmax → IsPrimitives P 𝒳 PX ν g β Rmax X R V A →
      ∀ (k : Fin K) (t0 : ℝ), 0 < t0 →
      ∀ (Φ : (Fin d → ℝ) → (Fin d → ℝ) × ℝ → ℝ), (∀ ξ, Measurable (Φ ξ)) →
      ∀ (M : ℝ), 0 < M → (∀ ξ, l1 ξ ≤ b → ∀ p, |Φ ξ p| ≤ M) →
      ∀ (L : ℝ), 0 ≤ L →
      (∀ ξ ξ', l1 ξ ≤ b → l1 ξ' ≤ b → ∀ p, |Φ ξ p - Φ ξ' p| ≤ L * l1 (ξ - ξ')) →
      ∀ (T : ℕ) (m : ℝ), ∑ s ∈ Finset.Icc 1 T, min 1 (t0 / s) / K ≤ m →
      ∀ τ : ℝ, 0 < τ → τ ≤ 4 * m * M →
      P.real {ω | ∃ ξ, l1 ξ ≤ b ∧
          τ + 2 * L * η * ((randomSet t0 (fun s => V s ω) (fun s => A s ω) k T).card : ℝ) ≤
          |∑ s ∈ randomSet t0 (fun s => V s ω) (fun s => A s ω) k T,
            (Φ ξ (X s ω, R s ω k) - ∫ x, (∫ r, Φ ξ (x, r) * g r (x ⬝ᵥ β k) ∂ν) ∂PX)|} ≤
        N * (2 * Real.exp (-(τ ^ 2 / (16 * m * M ^ 2)))) := by
  obtain ⟨Net, hNb, hNcov⟩ := l1_ball_net (d := d) b η hb hη
  refine ⟨Net.card, ?_⟩
  intro Ω _ P _ 𝒳 PX ν g β Rmax X R V A hglm hprim k t0 ht0 Φ hΦm M hM0 hΦb L hL0 hΦL T m hm
    τ hτ hτm
  set E : (Fin d → ℝ) → ℝ := fun ξ => ∫ x, (∫ r, Φ ξ (x, r) * g r (x ⬝ᵥ β k) ∂ν) ∂PX with hEdef
  have hZm : Measurable (fun ω => (X 1 ω, R 1 ω k)) :=
    (hprim.measurable_X 1 le_rfl).prodMk ((measurable_pi_apply k).comp (hprim.measurable_R 1 le_rfl))
  have hEq : ∀ ξ, l1 ξ ≤ b → E ξ = ∫ ω, Φ ξ (X 1 ω, R 1 ω k) ∂P := fun ξ hξ =>
    (integral_XR_eq P 𝒳 PX ν g β Rmax X R V A hglm hprim 1 le_rfl k (Φ ξ) (hΦm ξ) M
      (hΦb ξ hξ)).symm
  have hInt : ∀ ξ, l1 ξ ≤ b → Integrable (fun ω => Φ ξ (X 1 ω, R 1 ω k)) P := fun ξ hξ =>
    Integrable.of_bound ((hΦm ξ).comp hZm).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hΦb ξ hξ _)
  have hE : ∀ ξ ξ', l1 ξ ≤ b → l1 ξ' ≤ b → |E ξ - E ξ'| ≤ L * l1 (ξ - ξ') := by
    intro ξ ξ' hξ hξ'
    rw [hEq ξ hξ, hEq ξ' hξ', ← integral_sub (hInt ξ hξ) (hInt ξ' hξ')]
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ ω, |Φ ξ (X 1 ω, R 1 ω k) - Φ ξ' (X 1 ω, R 1 ω k)| ∂P
        ≤ ∫ _ω, L * l1 (ξ - ξ') ∂P :=
          integral_mono ((hInt ξ hξ).sub (hInt ξ' hξ')).abs (integrable_const _)
            (fun ω => hΦL ξ ξ' hξ hξ' _)
      _ = L * l1 (ξ - ξ') := by simp
  -- the event is contained in a finite union over the net
  set S : Ω → Finset ℕ := fun ω => randomSet t0 (fun s => V s ω) (fun s => A s ω) k T with hS
  have hsub : {ω | ∃ ξ, l1 ξ ≤ b ∧ τ + 2 * L * η * ((S ω).card : ℝ) ≤
      |∑ s ∈ S ω, (Φ ξ (X s ω, R s ω k) - E ξ)|} ⊆
      ⋃ ξ' ∈ Net, {ω | τ ≤ |∑ s ∈ S ω, (Φ ξ' (X s ω, R s ω k) - E ξ')|} := by
    rintro ω ⟨ξ, hξ, hineq⟩
    obtain ⟨ξ', hξ'N, hdist⟩ := hNcov ξ hξ
    have hξ' := hNb ξ' hξ'N
    refine Set.mem_iUnion₂.mpr ⟨ξ', hξ'N, ?_⟩
    show τ ≤ |∑ s ∈ S ω, (Φ ξ' (X s ω, R s ω k) - E ξ')|
    have hdiff : |∑ s ∈ S ω, (Φ ξ (X s ω, R s ω k) - E ξ) -
        ∑ s ∈ S ω, (Φ ξ' (X s ω, R s ω k) - E ξ')| ≤ 2 * L * η * ((S ω).card : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ s ∈ S ω, |Φ ξ (X s ω, R s ω k) - E ξ - (Φ ξ' (X s ω, R s ω k) - E ξ')|
          ≤ ∑ _s ∈ S ω, 2 * L * η := by
            refine Finset.sum_le_sum fun s _ => ?_
            have h1 := hΦL ξ ξ' hξ hξ' (X s ω, R s ω k)
            have h2 := hE ξ ξ' hξ hξ'
            have h3 : L * l1 (ξ - ξ') ≤ L * η := mul_le_mul_of_nonneg_left hdist hL0
            calc |Φ ξ (X s ω, R s ω k) - E ξ - (Φ ξ' (X s ω, R s ω k) - E ξ')|
                = |(Φ ξ (X s ω, R s ω k) - Φ ξ' (X s ω, R s ω k)) - (E ξ - E ξ')| := by ring_nf
              _ ≤ |Φ ξ (X s ω, R s ω k) - Φ ξ' (X s ω, R s ω k)| + |E ξ - E ξ'| := abs_sub _ _
              _ ≤ 2 * L * η := by linarith
        _ = 2 * L * η * ((S ω).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have := abs_sub_abs_le_abs_sub (∑ s ∈ S ω, (Φ ξ (X s ω, R s ω k) - E ξ))
      (∑ s ∈ S ω, (Φ ξ' (X s ω, R s ω k) - E ξ'))
    linarith
  calc P.real {ω | ∃ ξ, l1 ξ ≤ b ∧ τ + 2 * L * η * ((S ω).card : ℝ) ≤
        |∑ s ∈ S ω, (Φ ξ (X s ω, R s ω k) - E ξ)|}
      ≤ P.real (⋃ ξ' ∈ Net, {ω | τ ≤ |∑ s ∈ S ω, (Φ ξ' (X s ω, R s ω k) - E ξ')|}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ ξ' ∈ Net, P.real {ω | τ ≤ |∑ s ∈ S ω, (Φ ξ' (X s ω, R s ω k) - E ξ')|} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _ξ' ∈ Net, 2 * Real.exp (-(τ ^ 2 / (16 * m * M ^ 2))) := by
        refine Finset.sum_le_sum fun ξ' hξ'N => ?_
        exact random_sample_concentration P 𝒳 PX ν g β Rmax X R V A hglm hprim k t0 ht0 (Φ ξ')
          (hΦm ξ') M hM0 (hΦb ξ' (hNb ξ' hξ'N)) T m hm τ hτ hτm
    _ = Net.card * (2 * Real.exp (-(τ ^ 2 / (16 * m * M ^ 2)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]

