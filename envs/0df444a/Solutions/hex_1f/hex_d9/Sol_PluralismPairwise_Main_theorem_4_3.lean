-- Prove2me | solution 1 for PluralismPairwise.Main.theorem_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:13:24.208527+00:00
-- url     : https://prove2.me/submissions/6bfe09a1-47e0-4e6e-bfb9-f283d125f206

import Theorems.hex_67.hex_39.Thm_PluralismPairwise_Main_lemma_2_2
import Theorems.hex_7e.hex_06.Thm_PluralismPairwise_Main_lemma_A_1
import Theorems.hex_b0.hex_2f.Thm_PluralismPairwise_Main_linear_priority_models_perfectly_separable

open PluralismPairwise.Main

theorem solution {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    {Y : X → Type*} [∀ x, Fintype (Y x)] {d : ℕ} (psi : (x : X) → Y x → Fin d → ℝ)
    (hpsi : FeatureBounded psi) (theta : Fin d → ℝ) (htheta : ∀ j, 0 ≤ theta j)
    (htheta_pos : 0 < l1 theta) (h : LinkFunction)
    (phi : RuleAggregator (Rule X Y)) (hunanimous : Unanimous phi) :
    let w : Fin d → ℝ := fun j => theta j / l1 theta
    ∀ beta, 0 < beta →
      (∀ q, srumResponse h beta (linearScore theta psi) q =
        zeroResponse h (beta * (Fintype.card X : ℝ) * l1 theta)
          phi (linearPriorityModel psi w) q) ∧
      (∀ S : Set (Rule X Y),
        argMaxOn S (aggregateUtility (linearPriorityModel psi w)) =
          argMaxOn S (fun F => ∑ x, linearScore theta psi x (F x))) := by
  intro w beta hbeta
  set L := l1 theta with hLdef
  set n : ℝ := (Fintype.card X : ℝ) with hn
  have hX : (0 : ℝ) < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  have hl1 : L = ∑ j, theta j := Finset.sum_congr rfl fun j _ => abs_of_nonneg (htheta j)
  set M := linearPriorityModel psi w with hM
  have hmodel : IsPriorityModel M := by
    refine ⟨fun j => div_nonneg (htheta j) htheta_pos.le, ?_⟩
    show ∑ j, theta j / L = 1
    rw [← Finset.sum_div, ← hl1, div_self htheta_pos.ne']
  have hbound : ∀ (G : Rule X Y) (j : Fin d),
      0 ≤ (1 / n) * ∑ x, psi x (G x) j ∧ (1 / n) * ∑ x, psi x (G x) j ≤ 1 := by
    intro G j
    have hs0 : 0 ≤ ∑ x, psi x (G x) j :=
      Finset.sum_nonneg fun x _ => (hpsi x (G x) j).1
    have hs1 : ∑ x, psi x (G x) j ≤ n := by
      calc ∑ x, psi x (G x) j ≤ ∑ _x : X, (1 : ℝ) :=
            Finset.sum_le_sum fun x _ => (hpsi x (G x) j).2
        _ = n := by simp [hn]
    refine ⟨mul_nonneg (by positivity) hs0, ?_⟩
    rw [one_div, inv_mul_le_iff₀ hX]; linarith
  have hnorm : IsNormalized M := by
    intro j F F'
    have h1 := hbound F j
    have h2 := hbound F' j
    show |(1 / n) * ∑ x, psi x (F x) j - (1 / n) * ∑ x, psi x (F' x) j| ≤ 1
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hsep := linear_priority_models_perfectly_separable psi w
  have hb' : 0 < beta * n * L := by positivity
  refine ⟨fun q => ?_, fun S => ?_⟩
  · have hdec := lemma_A_1 phi hunanimous M hmodel hnorm q
      (fun j => (1 / n) * (psi q.x q.y j - psi q.x q.y' j)) (fun j F => hsep.2 q j F)
    have hkey : beta * n * L * decisiveness phi M q =
        beta * (linearScore theta psi q.x q.y - linearScore theta psi q.x q.y') := by
      rw [hdec]
      simp only [hM, linearPriorityModel, w, linearScore, dot]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      try rw [← hLdef]
      try rw [← hn]
      field_simp
    rw [(lemma_2_2 h _ hb' phi M hmodel hnorm q).2.2.2.2]
    funext r
    cases r
    · simp only [srumResponse, scaledLink, hkey]
    · simp only [srumResponse, scaledLink, mul_neg, hkey, h.symmetric]
    · rfl
    · rfl
  · have hU : ∀ F : Rule X Y, aggregateUtility M F =
        (1 / (n * L)) * ∑ x, linearScore theta psi x (F x) := by
      intro F
      simp only [aggregateUtility, hM, linearPriorityModel, w, linearScore, dot]
      rw [Finset.sum_comm (f := fun x j => theta j * psi x (F x) j)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      try rw [← hLdef]
      try rw [← hn]
      field_simp
    have hc : 0 < 1 / (n * L) := by positivity
    ext F
    simp only [argMaxOn, Set.mem_ofPred_eq, hU]
    constructor
    · rintro ⟨hF, hmax⟩
      exact ⟨hF, fun G hG => le_of_mul_le_mul_left (hmax G hG) hc⟩
    · rintro ⟨hF, hmax⟩
      exact ⟨hF, fun G hG => mul_le_mul_of_nonneg_left (hmax G hG) hc.le⟩
