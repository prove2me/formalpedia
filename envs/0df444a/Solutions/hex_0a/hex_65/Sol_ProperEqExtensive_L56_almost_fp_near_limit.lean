-- Prove2me | solution 1 for ProperEqExtensive.L56.almost_fp_near_limit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:36:15.370777+00:00
-- url     : https://prove2.me/submissions/68dda46e-bcc0-4125-b6ae-8a2517b9d5f1

import Mathlib

open Filter Topology

namespace ProperEqExtensive
namespace AFP

def limSet {d : ℕ} (K : Set (Fin d → ℝ)) (F : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  {y | ∃ (e : ℕ → ℝ) (x : ℕ → Fin d → ℝ), (∀ k, 0 < e k) ∧ Tendsto e atTop (𝓝 0) ∧
    (∀ k, x k ∈ K ∧ F (e k) (x k) = x k) ∧ Tendsto x atTop (𝓝 y)}

theorem afp_stepA {d : ℕ} (K : Set (Fin d → ℝ)) (hK : IsCompact K)
    (F : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (η : ℝ) (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ y ∈ K, F ε y = y →
      ∃ a ∈ limSet K F, dist y a < η := by
  by_contra hcon
  push Not at hcon
  have hc : ∀ n : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / ((n : ℝ) + 1) ∧ ∃ y ∈ K, F ε y = y ∧
      ∀ a ∈ limSet K F, η ≤ dist y a := by
    intro n
    obtain ⟨ε, h1, h2, y, hy, h3, h4⟩ := hcon (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨ε, h1, h2, y, hy, h3, h4⟩
  choose e he0 he1 y hyK hyF hfar using hc
  obtain ⟨ys, _, φ, hφ, hlim⟩ := hK.tendsto_subseq hyK
  have he : Tendsto (fun n => e (φ n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact squeeze_zero (fun n => (he0 (φ n)).le) (fun n => he1 (φ n)) (h1.comp hφ.tendsto_atTop)
  have hmem : ys ∈ limSet K F :=
    ⟨fun n => e (φ n), fun n => y (φ n), fun n => he0 (φ n), he,
      fun n => ⟨hyK (φ n), hyF (φ n)⟩, hlim⟩
  have hd : Tendsto (fun n => dist (y (φ n)) ys) atTop (𝓝 0) :=
    (tendsto_iff_dist_tendsto_zero).1 hlim
  obtain ⟨n, hn⟩ := ((tendsto_order.1 hd).2 η hη).exists
  exact absurd (hfar (φ n) ys hmem) (not_le.2 hn)

theorem afp_stepB {d : ℕ} (K : Set (Fin d → ℝ)) (hK : IsCompact K)
    (G : (Fin d → ℝ) → (Fin d → ℝ)) (hG : ContinuousOn G K) (η : ℝ) (hη : 0 < η) :
    ∃ ε' : ℝ, 0 < ε' ∧ ∀ x ∈ K, dist (G x) x ≤ ε' → ∃ y ∈ K, G y = y ∧ dist x y < η := by
  by_contra hcon
  push Not at hcon
  have hc : ∀ n : ℕ, ∃ x ∈ K, dist (G x) x ≤ 1 / ((n : ℝ) + 1) ∧
      ∀ y ∈ K, G y = y → η ≤ dist x y := by
    intro n
    obtain ⟨x, hx, h1, h2⟩ := hcon (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨x, hx, h1, h2⟩
  choose x hxK hxG hfar using hc
  obtain ⟨xs, hxs, φ, hφ, hlim⟩ := hK.tendsto_subseq hxK
  have hGlim : Tendsto (fun n => G (x (φ n))) atTop (𝓝 (G xs)) :=
    ((hG xs hxs).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => hxK (φ n)⟩))
  have hdist : Tendsto (fun n => dist (G (x (φ n))) (x (φ n))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact squeeze_zero (fun n => dist_nonneg) (fun n => hxG (φ n)) (h1.comp hφ.tendsto_atTop)
  have hfix : G xs = xs := by
    have h2 : Tendsto (fun n => dist (G (x (φ n))) (x (φ n))) atTop (𝓝 (dist (G xs) xs)) :=
      hGlim.dist hlim
    exact dist_eq_zero.1 (tendsto_nhds_unique h2 hdist)
  have hd : Tendsto (fun n => dist (x (φ n)) xs) atTop (𝓝 0) :=
    (tendsto_iff_dist_tendsto_zero).1 hlim
  obtain ⟨n, hn⟩ := ((tendsto_order.1 hd).2 η hη).exists
  exact absurd (hfar (φ n) xs hxs hfix) (not_le.2 hn)

theorem afp_main {d : ℕ} (K : Set (Fin d → ℝ)) (hK : IsCompact K)
    (F : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (hF : ∀ ε : ℝ, 0 < ε → ContinuousOn (F ε) K)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∃ ε' : ℝ, 0 < ε' ∧ ∀ x ∈ K,
      dist (F ε x) x ≤ ε' → ∃ a ∈ limSet K F, dist x a ≤ δ := by
  obtain ⟨ε₀, hε₀, hA⟩ := afp_stepA K hK F (δ / 2) (by positivity)
  refine ⟨ε₀, hε₀, fun ε hε hεle => ?_⟩
  obtain ⟨ε', hε', hB⟩ := afp_stepB K hK (F ε) (hF ε hε) (δ / 2) (by positivity)
  refine ⟨ε', hε', fun x hx hxF => ?_⟩
  obtain ⟨y, hyK, hyF, hxy⟩ := hB x hx hxF
  obtain ⟨a, ha, hya⟩ := hA ε hε hεle y hyK hyF
  exact ⟨a, ha, by linarith [dist_triangle x y a]⟩

end AFP
end ProperEqExtensive

theorem solution {d : ℕ} (K : Set (Fin d → ℝ)) (hK : IsCompact K) (F : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (hF : ∀ ε : ℝ, 0 < ε → ContinuousOn (F ε) K) (δ : ℝ) (hδ : 0 < δ) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∃ ε' : ℝ, 0 < ε' ∧ ∀ x ∈ K, dist (F ε x) x ≤ ε' → ∃ a : Fin d → ℝ, (∃ (e : ℕ → ℝ) (y : ℕ → Fin d → ℝ), (∀ k, 0 < e k) ∧ Tendsto e atTop (𝓝 0) ∧ (∀ k, y k ∈ K ∧ F (e k) (y k) = y k) ∧ Tendsto y atTop (𝓝 a)) ∧ dist x a ≤ δ :=
  ProperEqExtensive.AFP.afp_main K hK F hF δ hδ
