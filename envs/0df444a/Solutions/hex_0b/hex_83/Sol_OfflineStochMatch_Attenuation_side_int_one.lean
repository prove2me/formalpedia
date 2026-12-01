-- Prove2me | solution 1 for OfflineStochMatch.Attenuation.side_int_one
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T05:21:23.069912+00:00
-- url     : https://prove2.me/submissions/0a71e27a-ecfc-4f07-9bc1-e379b74b8df6
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_20.hex_28.Def_OfflineStochMatch_Attenuation_Setting
import Definitions.hex_4a.hex_dc.Def_OfflineStochMatch_Attenuation_SideProb
import Theorems.hex_69.hex_67.Thm_OfflineStochMatch_Attenuation_side_int_own
import Theorems.hex_ce.hex_64.Thm_OfflineStochMatch_Attenuation_sideProb_eq_sum

namespace OfflineStochMatch.Attenuation.OwnAux

/-- The Poisson cdf `μ ↦ Pr[Pois(μ) < n]` is nonincreasing on `[0, ∞)`. -/
theorem pois_cdf_antitone (n : ℕ) :
    AntitoneOn (fun μ : ℝ => ∑ k ∈ Finset.range n, Real.exp (-μ) * μ ^ k / (k.factorial : ℝ))
      (Set.Ici 0) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro a _ b _ _; simp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  have hd : ∀ μ : ℝ, HasDerivAt
      (fun μ : ℝ => ∑ k ∈ Finset.range (m + 1), Real.exp (-μ) * μ ^ k / (k.factorial : ℝ))
      (-(Real.exp (-μ) * μ ^ m / (m.factorial : ℝ))) μ := by
    intro μ
    induction m with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      exact (hasDerivAt_neg μ).exp.congr_deriv (by ring)
    | succ m ih =>
      have heq : (fun μ : ℝ => ∑ k ∈ Finset.range (m + 1 + 1),
          Real.exp (-μ) * μ ^ k / (k.factorial : ℝ)) =
          fun μ => (∑ k ∈ Finset.range (m + 1), Real.exp (-μ) * μ ^ k / (k.factorial : ℝ)) +
            Real.exp (-μ) * μ ^ (m + 1) / ((m + 1).factorial : ℝ) := by
        funext μ; rw [Finset.sum_range_succ]
      rw [heq]
      have h2 : HasDerivAt (fun μ : ℝ => Real.exp (-μ) * μ ^ (m + 1) / ((m + 1).factorial : ℝ))
          ((Real.exp (-μ) * (-1) * μ ^ (m + 1) +
            Real.exp (-μ) * (((m + 1 : ℕ) : ℝ) * μ ^ m)) / ((m + 1).factorial : ℝ)) μ := by
        have a1 := (hasDerivAt_neg μ).exp
        have a2 := hasDerivAt_pow (m + 1) μ
        refine ((a1.mul a2).div_const ((m + 1).factorial : ℝ)).congr_deriv ?_
        simp
      refine (ih.add h2).congr_deriv ?_
      rw [Nat.factorial_succ]
      have hk : (m.factorial : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
  · exact (continuous_iff_continuousAt.2 fun μ => (hd μ).continuousAt).continuousOn
  · exact fun μ _ => (hd μ).differentiableAt.differentiableWithinAt
  · intro μ hμ
    rw [interior_Ici] at hμ
    rw [(hd μ).deriv]
    have : 0 ≤ Real.exp (-μ) * μ ^ m / (m.factorial : ℝ) := by
      have := le_of_lt (Set.mem_Ioi.1 hμ); positivity
    linarith

/-- Pointwise comparison of Poisson envelopes (more total mass, or failure mass relabelled as
kill mass, lowers the envelope). -/
theorem env_mono (n : ℕ) (x K L K' L' : ℝ) (hx : 0 ≤ x) (hL : 0 ≤ L) (hLL : L ≤ L')
    (hT : K' + L' ≤ K + L) :
    Real.exp (-(x * K)) * ∑ k ∈ Finset.range n, Real.exp (-(x * L)) * (x * L) ^ k / (k.factorial : ℝ)
      ≤ Real.exp (-(x * K')) *
          ∑ k ∈ Finset.range n, Real.exp (-(x * L')) * (x * L') ^ k / (k.factorial : ℝ) := by
  have h1 : ∀ (A B : ℝ), Real.exp (-(x * A)) *
      ∑ k ∈ Finset.range n, Real.exp (-(x * B)) * (x * B) ^ k / (k.factorial : ℝ) =
      Real.exp (-(x * (A + B))) * ∑ k ∈ Finset.range n, (x * B) ^ k / (k.factorial : ℝ) := by
    intro A B
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [show -(x * (A + B)) = -(x * A) + -(x * B) by ring, Real.exp_add]; ring
  rw [h1, h1]
  apply mul_le_mul
  · exact Real.exp_le_exp.2 (by nlinarith)
  · apply Finset.sum_le_sum; intro k _
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hLL hx) k
  · exact Finset.sum_nonneg (fun k _ => by positivity)
  · exact (Real.exp_pos _).le

/-- Lowering both the kill mass and the failure mass raises the envelope. -/
theorem env_mono' (n : ℕ) (x K L K' L' : ℝ) (hx : 0 ≤ x) (hL' : 0 ≤ L') (hLL : L' ≤ L)
    (hKK : K' ≤ K) :
    Real.exp (-(x * K)) * ∑ k ∈ Finset.range n, Real.exp (-(x * L)) * (x * L) ^ k / (k.factorial : ℝ)
      ≤ Real.exp (-(x * K')) *
          ∑ k ∈ Finset.range n, Real.exp (-(x * L')) * (x * L') ^ k / (k.factorial : ℝ) := by
  have hanti := pois_cdf_antitone n
  have h := hanti (Set.mem_Ici.2 (mul_nonneg hx hL')) (Set.mem_Ici.2 (mul_nonneg hx (hL'.trans hLL)))
    (mul_le_mul_of_nonneg_left hLL hx)
  simp only at h
  apply mul_le_mul (Real.exp_le_exp.2 (by nlinarith)) h
  · exact Finset.sum_nonneg (fun k _ => by have := mul_nonneg hx (hL'.trans hLL); positivity)
  · exact (Real.exp_pos _).le

end OfflineStochMatch.Attenuation.OwnAux

open OfflineStochMatch.Attenuation OfflineStochMatch.Attenuation.OwnAux MeasureTheory in
theorem solution {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : EdmondsMatching65.Polyhedron.Graph V E) (p y : E → ℝ) (t : V → ℕ∞) (aT : ℝ → ℝ)
    (hp : ∀ f, 0 ≤ p f ∧ p f ≤ 1) (hy : ∀ f, 0 ≤ y f ∧ y f ≤ 1)
    (haT : aT = expAtt (1 / 2) ∨ aT = linAtt (1 / 2)) (e : E) (r : V)
    (n : ℕ) (hn : 2 ≤ n) (htn : t r = n) (K L : ℝ) (_hK0 : 0 ≤ K) (hK1 : K ≤ 1)
    (hL0 : 0 ≤ L) (hL1 : L ≤ (n : ℝ) - 1)
    (hz : ∑ f ∈ otherIncident G e r, p f * y f ≤ K)
    (hY : ∑ f ∈ otherIncident G e r, y f ≤ K + L) :
    ∫ x in (0 : ℝ)..1, Real.exp (-(x * K)) *
        ∑ k ∈ Finset.range n, Real.exp (-(x * L)) * (x * L) ^ k / (k.factorial : ℝ)
      ≤ ∫ x in (0 : ℝ)..1, sideProb G p t y aT e r x := by
  set m := ∑ f ∈ otherIncident G e r, p f * y f with hm
  set F := ∑ f ∈ otherIncident G e r, (1 - p f) * y f with hF
  set δ := max 0 (F - ((n : ℝ) - 1)) with hδ
  have hmF : m + F = ∑ f ∈ otherIncident G e r, y f := by
    rw [hm, hF, ← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro f _; ring
  have hF0 : 0 ≤ F := Finset.sum_nonneg fun f _ =>
    mul_nonneg (by linarith [(hp f).2]) (hy f).1
  have hδ0 : 0 ≤ δ := le_max_left _ _
  have hbud : m + δ ≤ 1 := by
    rcases le_total (F - ((n : ℝ) - 1)) 0 with h | h
    · rw [hδ, max_eq_left h]; linarith
    · rw [hδ, max_eq_right h]; linarith
  have key := side_int_own G p y t aT hp hy haT e r n hn htn m F δ hm hF hδ hbud
  refine le_trans ?_ key
  apply intervalIntegral.integral_mono_on zero_le_one
  · apply Continuous.intervalIntegrable; fun_prop
  · apply Continuous.intervalIntegrable; fun_prop
  intro x hx
  have hx0 := hx.1
  by_cases hFL : F ≤ L
  · have hδz : δ = 0 := by
      rw [hδ]; apply max_eq_left; linarith
    rw [hδz, add_zero, sub_zero]
    exact env_mono' n x K L m F hx0 hF0 hFL hz
  · push Not at hFL
    apply env_mono n x K L (m + δ) (F - δ) hx0 hL0
    · rcases le_total (F - ((n : ℝ) - 1)) 0 with h | h
      · rw [hδ, max_eq_left h]; linarith
      · rw [hδ, max_eq_right h]; linarith
    · linarith
