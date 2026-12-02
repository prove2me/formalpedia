-- Prove2me | solution 1 for GMCPBandit.Regret.estOn_oracle_error
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:25:13.540685+00:00
-- url     : https://prove2.me/submissions/2ec59fcf-db45-428e-9c0e-c8b85c2c65b5

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm
import Theorems.hex_5a.hex_ab.Thm_GMCPBandit_Regret_two_step_oracle_error
import Theorems.hex_8f.hex_92.Thm_GMCPBandit_Regret_glm_loss_subgradient
import Theorems.hex_7a.hex_13.Thm_GMCPBandit_Regret_glm_loss_taylor_lower

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

private lemma wo_reindex (S : Finset ℕ) (f : ℕ → ℝ) :
    ∑ j : Fin S.card, f (S.orderEmbOfFin rfl j) = ∑ s ∈ S, f s := by
  conv_rhs => rw [← S.map_orderEmbOfFin_univ rfl]
  rw [Finset.sum_map]
  rfl

private lemma wo_l1_seg {d : ℕ} (v w : Fin d → ℝ) (b τ : ℝ) (hv : l1 v ≤ b) (hw : l1 w ≤ b)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : l1 (v + τ • (w - v)) ≤ b := by
  have h : ∀ i, |(v + τ • (w - v)) i| ≤ (1 - τ) * |v i| + τ * |w i| := by
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have : v i + τ * (w i - v i) = (1 - τ) * v i + τ * w i := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hτ.2] : (0 : ℝ) ≤ 1 - τ),
      abs_of_nonneg hτ.1]
  calc l1 (v + τ • (w - v)) ≤ ∑ i, ((1 - τ) * |v i| + τ * |w i|) := Finset.sum_le_sum fun i _ => h i
    _ = (1 - τ) * l1 v + τ * l1 w := by
        unfold l1; rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ (1 - τ) * b + τ * b := by
        have h1 : 0 ≤ 1 - τ := by linarith [hτ.2]
        nlinarith [hτ.1]
    _ = b := by ring

end GMCPBandit.Regret

open GMCPBandit.Regret

theorem solution {d : ℕ} (g : ℝ → ℝ → ℝ) (Rmax b : ℝ) (sel : WLSelector d)
    (hsel : IsWLSelector g Rmax b sel)
    (hF : ∀ r ∈ Set.Icc (-Rmax) Rmax,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun η => negLogDens g r η) ∧
      ConvexOn ℝ Set.univ (fun η => negLogDens g r η))
    (W : Finset ℕ) (hW : W.Nonempty) (x : ℕ → Fin d → ℝ) (y : ℕ → ℝ)
    (hy : ∀ s ∈ W, y s ∈ Set.Icc (-Rmax) Rmax) (S : Finset (Fin d)) (βs : Fin d → ℝ)
    (hβs : l1 βs ≤ b) (hsupp : ∀ j, j ∉ S → βs j = 0) (lam a c : ℝ) (hlam : 0 < lam)
    (hc : 0 < c) (hca : 15 ≤ c * a) (γ : ℝ) (hγ0 : 0 ≤ γ)
    (hγ : ∀ i, |(∑ s ∈ W, deriv (fun η => negLogDens g (y s) η) (x s ⬝ᵥ βs) * x s i) / W.card| ≤ γ)
    (hγlam : γ ≤ lam / 4) (hβmin : ∀ j ∈ S, 5 * lam / c + a * lam ≤ |βs j|)
    (hQ : ∀ ξ : Fin d → ℝ, l1 ξ ≤ b → ∀ u : Fin d → ℝ,
      l1 (restrictTo Sᶜ u) ≤ 3 * l1 (restrictTo S u) →
      2 * c * l1 (restrictTo S u) ^ 2 ≤
        (∑ s ∈ W, iteratedDeriv 2 (fun η => negLogDens g (y s) η) (x s ⬝ᵥ ξ) * (x s ⬝ᵥ u) ^ 2) /
          W.card) :
    l1 (estOn sel lam a W x y - βs) ≤ 4 * γ / c := by
  classical
  have hne : W ≠ ∅ := hW.ne_empty
  set n := W.card with hn
  have hn1 : 1 ≤ n := Finset.card_pos.mpr hW
  set e := W.orderEmbOfFin rfl with he
  set D : Fin n → (Fin d → ℝ) × ℝ := fun j => (x (e j), y (e j)) with hD
  have hDr : ∀ j, (D j).2 ∈ Set.Icc (-Rmax) Rmax := fun j => hy _ (W.orderEmbOfFin_mem rfl j)
  have hest : estOn sel lam a W x y = twoStepEst sel lam a n D := by
    unfold estOn; rw [if_neg hne]
  rw [hest]
  set G : Fin d → ℝ := fun i =>
    (∑ j, deriv (fun η => negLogDens g (D j).2 η) ((D j).1 ⬝ᵥ βs) * (D j).1 i) / n with hG
  have hGW : ∀ i, G i = (∑ s ∈ W, deriv (fun η => negLogDens g (y s) η) (x s ⬝ᵥ βs) * x s i) /
      W.card := by
    intro i
    simp only [hG, hD]
    rw [wo_reindex W (fun s => deriv (fun η => negLogDens g (y s) η) (x s ⬝ᵥ βs) * x s i)]
  have hγG : ∀ i, |G i| ≤ γ := fun i => by rw [hGW]; exact hγ i
  have hcurv : ∀ β' ∈ feasibleBall d b,
      l1 (restrictTo Sᶜ (β' - βs)) ≤ 3 * l1 (restrictTo S (β' - βs)) →
      c * l1 (restrictTo S (β' - βs)) ^ 2 ≤ (∑ j, negLogDens g (D j).2 ((D j).1 ⬝ᵥ β')) / n -
        (∑ j, negLogDens g (D j).2 ((D j).1 ⬝ᵥ βs)) / n - G ⬝ᵥ (β' - βs) := by
    intro β' hβ' hu
    have hQ' : ∀ τ ∈ Set.Icc (0 : ℝ) 1, 2 * c * l1 (restrictTo S (β' - βs)) ^ 2 ≤
        (∑ j, iteratedDeriv 2 (fun η => negLogDens g (D j).2 η) ((D j).1 ⬝ᵥ (βs + τ • (β' - βs))) *
          ((D j).1 ⬝ᵥ (β' - βs)) ^ 2) / n := by
      intro τ hτ
      have h := hQ (βs + τ • (β' - βs)) (wo_l1_seg βs β' b τ hβs hβ' hτ) (β' - βs) hu
      simp only [hD]
      rw [wo_reindex W (fun s => iteratedDeriv 2 (fun η => negLogDens g (y s) η)
        (x s ⬝ᵥ (βs + τ • (β' - βs))) * (x s ⬝ᵥ (β' - βs)) ^ 2)]
      exact h
    have := glm_loss_taylor_lower g Rmax (fun r hr => (hF r hr).1) D hDr βs (β' - βs) _ hQ'
    rw [add_sub_cancel] at this
    have e2 : 2 * c * l1 (restrictTo S (β' - βs)) ^ 2 / 2 = c * l1 (restrictTo S (β' - βs)) ^ 2 := by
      ring
    rw [e2] at this
    exact this
  exact two_step_oracle_error g Rmax b sel hsel n hn1 D hDr S βs G hβs hsupp lam a c hlam hc hca
    (fun j => (hγG j).trans hγlam) γ hγ0 hγG hγlam hβmin
    (fun β' _ => glm_loss_subgradient g Rmax hF D hDr βs β') hcurv

