-- Prove2me | solution 1 for MultiOmniRate.Lipschitz.lemma_2_6
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T15:28:51.92385+00:00
-- url     : https://prove2.me/submissions/21c4cae4-d09f-4488-95bb-ef97e317b644

import Mathlib
import Definitions.hex_67.hex_26.Def_MultiOmniRate_Lipschitz_Setting


open MeasureTheory ProbabilityTheory MultiOmniRate.Lipschitz

private lemma mo26_dot_sub {K : ℕ} (u w v : Fin K → ℝ) :
    dot u v - dot w v = dot (u - w) v := by
  unfold dot; rw [← Finset.sum_sub_distrib]; congr 1; ext k; simp [Pi.sub_apply]; ring

private lemma mo26_dot_le {K : ℕ} (u v : Fin K → ℝ) (hv : ∀ k, |v k| ≤ 1) :
    |dot u v| ≤ l1 u := by
  unfold dot l1
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (hv k) (abs_nonneg _)).trans (by simp)

private lemma mo26_l1_simplex {K : ℕ} {p : Fin K → ℝ} (hp : p ∈ stdSimplex ℝ (Fin K)) :
    l1 p = 1 := by
  unfold l1; rw [← hp.2]; exact Finset.sum_congr rfl fun k _ => abs_of_nonneg (hp.1 k)

private lemma mo26_bdd {K : ℕ} {A : Type*} (ℓ : BRLoss K A) {p : Fin K → ℝ}
    (hp : p ∈ stdSimplex ℝ (Fin K)) : BddBelow (Set.range fun a => dot p (ℓ.loss a)) := by
  refine ⟨-1, ?_⟩
  rintro _ ⟨a, rfl⟩
  have h := mo26_dot_le p (ℓ.loss a) (ℓ.bounded a)
  rw [mo26_l1_simplex hp] at h
  exact (abs_le.mp h).1

private lemma mo26_le {K : ℕ} {A : Type*} (ℓ : BRLoss K A) {p : Fin K → ℝ}
    (hp : p ∈ stdSimplex ℝ (Fin K)) (a : A) : bayesRisk ℓ.loss p ≤ dot p (ℓ.loss a) :=
  ciInf_le (mo26_bdd ℓ hp) a

private lemma mo26_eq {K : ℕ} {A : Type*} (ℓ : BRLoss K A) (p : Simplex K) :
    bayesRisk ℓ.loss p = dot (p : Fin K → ℝ) (ℓ.loss (ℓ.BR p)) := by
  have : Nonempty A := ⟨ℓ.BR p⟩
  exact le_antisymm (mo26_le ℓ p.2 _) (le_ciInf (ℓ.isBR p))

private lemma mo26_eq' {K : ℕ} {A : Type*} (ℓ : BRLoss K A) {p : Fin K → ℝ}
    (hp : p ∈ stdSimplex ℝ (Fin K)) :
    bayesRisk ℓ.loss p = dot p (ℓ.loss (ℓ.BR ⟨p, hp⟩)) :=
  mo26_eq ℓ ⟨p, hp⟩

theorem solution {K : ℕ} [NeZero K] (hK : 2 ≤ K) {A : Type*} (ℓ : BRLoss K A) :
    ConcaveOn ℝ (stdSimplex ℝ (Fin K)) (bayesRisk ℓ.loss) ∧
    (∀ p ∈ stdSimplex ℝ (Fin K), |bayesRisk ℓ.loss p| ≤ 1) ∧
    (∀ p ∈ stdSimplex ℝ (Fin K), ∀ p' ∈ stdSimplex ℝ (Fin K),
      |bayesRisk ℓ.loss p' - bayesRisk ℓ.loss p| ≤ l1 (p' - p)) ∧
    (∀ (p : Simplex K), ∀ p' ∈ stdSimplex ℝ (Fin K),
      bayesRisk ℓ.loss p' ≤ bayesRisk ℓ.loss p + dot (dLoss (ℓ.pr p)) (p' - (p : Fin K → ℝ))) := by
  -- one-sided Lipschitz bound through the best response at `p`
  have lip : ∀ p ∈ stdSimplex ℝ (Fin K), ∀ p' ∈ stdSimplex ℝ (Fin K),
      bayesRisk ℓ.loss p' ≤ bayesRisk ℓ.loss p + l1 (p' - p) := by
    intro p hp p' hp'
    rw [mo26_eq' ℓ hp]
    have h1 := mo26_le ℓ hp' (ℓ.BR ⟨p, hp⟩)
    have h2 := (abs_le.mp (mo26_dot_le (p' - p) _ (ℓ.bounded (ℓ.BR ⟨p, hp⟩)))).2
    rw [← mo26_dot_sub] at h2
    linarith
  refine ⟨⟨convex_stdSimplex ℝ (Fin K), ?_⟩, ?_, ?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    have hz : a • x + b • y ∈ stdSimplex ℝ (Fin K) :=
      convex_stdSimplex ℝ (Fin K) hx hy ha hb hab
    rw [mo26_eq' ℓ hz]
    set c := ℓ.BR ⟨_, hz⟩
    have e : dot (a • x + b • y) (ℓ.loss c) = a * dot x (ℓ.loss c) + b * dot y (ℓ.loss c) := by
      unfold dot; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]; congr 1; ext k; ring
    simp only [smul_eq_mul, e]
    exact add_le_add (mul_le_mul_of_nonneg_left (mo26_le ℓ hx c) ha)
      (mul_le_mul_of_nonneg_left (mo26_le ℓ hy c) hb)
  · intro p hp
    rw [mo26_eq' ℓ hp]
    have h := mo26_dot_le p _ (ℓ.bounded (ℓ.BR ⟨p, hp⟩))
    rwa [mo26_l1_simplex hp] at h
  · intro p hp p' hp'
    have h1 := lip p hp p' hp'
    have h2 := lip p' hp' p hp
    have e : l1 (p - p') = l1 (p' - p) := by
      unfold l1; exact Finset.sum_congr rfl fun k _ => by simp [abs_sub_comm]
    rw [abs_le]; constructor <;> linarith
  · intro p p' hp'
    rw [mo26_eq ℓ p]
    have h1 := mo26_le ℓ hp' (ℓ.BR p)
    have e : dot (dLoss (ℓ.pr p)) (p' - (p : Fin K → ℝ)) =
        dot p' (ℓ.loss (ℓ.BR p)) - dot (p : Fin K → ℝ) (ℓ.loss (ℓ.BR p)) := by
      have hs : ∑ k, (p' - (p : Fin K → ℝ)) k = 0 := by
        simp [Finset.sum_sub_distrib, hp'.2]
      unfold dot dLoss BRLoss.pr
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at hs ⊢
      rw [hs, mul_zero, sub_zero, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e]; linarith
