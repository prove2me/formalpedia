-- Prove2me | solution 1 for PriorAgnosticIC.corollary_B_1
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T06:00:59.673339+00:00
-- url     : https://prove2.me/submissions/58e9cd73-d16f-4bb2-9bc9-2321adbb0599

import Mathlib
import Definitions.hex_e5.hex_ec.Def_PriorAgnosticIC_IsTemporalBelief
import Definitions.hex_c4.hex_76.Def_PriorAgnosticIC_IsRewardModel
import Definitions.hex_98.hex_09.Def_PriorAgnosticIC_ExtRegretGuarantee
import Definitions.hex_d8.hex_4d.Def_PriorAgnosticIC_IsApproxICAgent
import Definitions.hex_62.hex_2c.Def_PriorAgnosticIC_Assumption41
import Definitions.hex_4d.hex_89.Def_PriorAgnosticIC_etaVal
import Definitions.hex_b4.hex_a2.Def_PriorAgnosticIC_dTV

import Theorems.hex_72.hex_d9.Thm_PriorAgnosticIC_lemma_B_1
import Theorems.hex_e9.hex_14.Thm_PriorAgnosticIC_theorem_4_2

set_option autoImplicit false
set_option maxHeartbeats 1200000

open MeasureTheory ProbabilityTheory PriorAgnosticIC

theorem solution {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A] {T : ℕ}
    (α Δ ρ : ℝ) (hα : 0 < α) (hΔ : 0 < Δ)
    (P : Fin T → Measure (Fin T → A → ℝ)) (κ : Fin T → Kernel (Fin T → A → ℝ) (Fin T → A → ℝ))
    (D : Fin T → Fin T → ℝ)
    (hP : ∀ i, IsRewardBelief (P i)) (hκ : ∀ i, IsRewardModel (κ i))
    (hD : ∀ i, IsTemporalBelief (D i))
    (h41 : ∀ i, Assumption41 (P i) (D i) α Δ) (h42 : ∀ i, Assumption42 (P i) ρ)
    (alg : BanditAlg A) (𝒞 : Set (Fin T → ℝ)) (h𝒞 : ∀ C ∈ 𝒞, IsTemporalBelief C)
    (B β : ℝ) (hβ : 0 ≤ β) (hclose : ∀ i, ∃ C ∈ convexHull ℝ 𝒞, dTV (D i) C ≤ β)
    (hB : ∀ C ∈ 𝒞, ExtRegretGuarantee alg C B) :
    ∀ i : Fin T, IsApproxICAgent alg (P i) (κ i) (D i)
      (epsExt (Fintype.card A) α Δ ρ (D i) (B + 2 * β)) := by
  letI : MeasurableSpace A := ⊤
  have hull : convexHull ℝ 𝒞 ⊆ {C | IsTemporalBelief C ∧ ExtRegretGuarantee alg C B} := by
    refine convexHull_min (fun C hC => ⟨h𝒞 C hC, hB C hC⟩) ?_
    intro X hX Y hY a b ha hb hab
    obtain ⟨hX, rX⟩ := hX
    obtain ⟨hY, rY⟩ := hY
    refine ⟨⟨fun t => ?_, ?_⟩, ?_⟩
    · exact add_nonneg (mul_nonneg ha (hX.1 t)) (mul_nonneg hb (hY.1 t))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hX.2, hY.2, mul_one, hab]
    intro u hu
    have bound (I : Fin T → A) : extRegret (a • X + b • Y) u I ≤
        a * extRegret X u I + b * extRegret Y u I := by
      refine Finset.sup'_le _ _ fun c _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left (Finset.le_sup'
        (f := fun z => ∑ t, X t * (u t z - u t (I t))) (Finset.mem_univ c)) ha)
        (mul_le_mul_of_nonneg_left (Finset.le_sup'
        (f := fun z => ∑ t, Y t * (u t z - u t (I t))) (Finset.mem_univ c)) hb)
    calc
      _ ≤ a * expExtRegret alg X u + b * expExtRegret alg Y u := by
        unfold expExtRegret
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun I _ => ?_
        rw [mul_left_comm a, mul_left_comm b, ← mul_add]
        exact mul_le_mul_of_nonneg_left (bound I) (Finset.prod_nonneg fun _ _ => alg.prob_nonneg _ _ _ _)
      _ ≤ a * B + b * B := add_le_add (mul_le_mul_of_nonneg_left (rX u hu) ha)
        (mul_le_mul_of_nonneg_left (rY u hu) hb)
      _ = B := by rw [← add_mul, hab, one_mul]
  refine theorem_4_2 α Δ ρ hα hΔ P κ D hP hκ hD h41 h42 alg (fun _ => B + 2 * β) ?_
  intro i u hu
  obtain ⟨C, hC, hd⟩ := hclose i
  obtain ⟨hc, hr⟩ := hull hC
  have h := (lemma_B_1 (A := A) (D i) C (hD i) hc).2.2 alg u hu
  linarith [(abs_le.mp h).1, hr u hu]
