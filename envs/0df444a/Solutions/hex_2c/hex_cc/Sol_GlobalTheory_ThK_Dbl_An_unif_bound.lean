-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.An.unif_bound
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:16:34.07419+00:00
-- url     : https://prove2.me/submissions/efc23704-0473-40a3-a8b9-8e42c8465b95

import Definitions.hex_1a.hex_d7.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SWFull
import Definitions.hex_f4.hex_bd.Def_Development_WeilBound_ThetaLifts_LatticeBasics_RegOfBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.An
open Filter Topology Metric
open scoped BoundedContinuousFunction
variable {X : Type} {h : X → ℝ}
theorem solution (h1 : ∀ x, 1 ≤ h x) {V : Submodule ℂ (X → ℂ)} (hV : ∀ f ∈ V, ∃ (C : ℝ) (N : ℕ), ∀ x, ‖f x‖ ≤ C * h x ^ N)
    {D : Set ℂ} {H : ℂ → V} (hb : ∀ μ : V →ₗ[ℂ] ℂ, (∀ N : ℕ, ∃ C : ℝ, ∀ f : V, (∀ x, ‖f.1 x‖ ≤ h x ^ N) → ‖μ f‖ ≤ C) →
      ∃ C, ∀ s ∈ D, ‖μ (H s)‖ ≤ C) : ∃ (C : ℝ) (N : ℕ), ∀ s ∈ D, ∀ x, ‖(H s).1 x‖ ≤ C * h x ^ N := by
  by_contra hn
  push Not at hn
  choose s hs g hg using fun n : ℕ => hn (n * 2 ^ n) n
  have h0 : ∀ x, 0 < h x := fun x => one_pos.trans_le (h1 x)
  let w : ℕ → ℝ := fun n => (1 / 2) ^ n / h (g n) ^ n
  have w0 : ∀ n, 0 < w n := fun n => div_pos (by positivity) (pow_pos (h0 _) _)
  have est : ∀ N : ℕ, ∃ K : ℝ, ∀ (f : X → ℂ) (C : ℝ), (∀ x, ‖f x‖ ≤ C * h x ^ N) → ∀ (c : ℕ →ᵇ ℂ) n,
      ‖c n * (w n * f (g n))‖ ≤ C * K * ‖c‖ * (1 / 2) ^ n := fun N => by
    refine ⟨1 + ∑ m ∈ Finset.range N, h (g m) ^ N, fun f C hf c n => ?_⟩
    have C0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hf (g n))) (pow_pos (h0 _) _)
    have S0 : 0 ≤ ∑ m ∈ Finset.range N, h (g m) ^ N := Finset.sum_nonneg fun m _ => (pow_pos (h0 _) _).le
    have k : h (g n) ^ N / h (g n) ^ n ≤ 1 + ∑ m ∈ Finset.range N, h (g m) ^ N := by
      by_cases hN : n < N
      · refine (div_le_self (pow_pos (h0 _) _).le (one_le_pow₀ (h1 _))).trans (le_add_of_nonneg_of_le zero_le_one ?_)
        exact Finset.single_le_sum (f := fun m => h (g m) ^ N) (fun m _ => (pow_pos (h0 _) _).le) (Finset.mem_range.2 hN)
      · exact ((div_le_one (pow_pos (h0 _) _)).2 (pow_le_pow_right₀ (h1 _) (not_lt.1 hN))).trans (le_add_of_nonneg_right S0)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (w0 n).le]
    calc _ ≤ ‖c‖ * (w n * (C * h (g n) ^ N)) := by gcongr; exacts [mul_nonneg (w0 n).le (norm_nonneg _), c.norm_coe_le_norm n, (w0 n).le, hf _]
      _ = C * (h (g n) ^ N / h (g n) ^ n) * ‖c‖ * (1 / 2) ^ n := by simp only [w]; ring
      _ ≤ _ := by gcongr
  have sm : ∀ (f : V) (c : ℕ →ᵇ ℂ), Summable fun n => c n * (w n * f.1 (g n)) := fun f c => by
    obtain ⟨C, N, hf⟩ := hV f.1 f.2
    obtain ⟨K, hK⟩ := est N
    exact .of_norm_bounded (summable_geometric_two.mul_left _) (hK f C hf c)
  have bd : ∀ N : ℕ, ∃ K : ℝ, ∀ (f : X → ℂ) (C : ℝ), (∀ x, ‖f x‖ ≤ C * h x ^ N) → ∀ c : ℕ →ᵇ ℂ,
      ‖∑' n, c n * (w n * f (g n))‖ ≤ C * K * 2 * ‖c‖ := fun N => (est N).imp fun K hK f C hf c =>
    (tsum_of_norm_bounded (hasSum_geometric_two.mul_left _) (hK f C hf c)).trans_eq (by ring)
  let B : V →ₗ[ℂ] (ℕ →ᵇ ℂ) →ₗ[ℂ] ℂ := LinearMap.mk₂ ℂ (fun f c => ∑' n, c n * (w n * f.1 (g n)))
    (fun f f' c => by rw [← (sm f c).tsum_add (sm f' c)]; simp [mul_add])
    (fun a f c => by rw [smul_eq_mul, ← tsum_mul_left]; exact tsum_congr fun n => by simp; ring)
    (fun f c c' => by rw [← (sm f c).tsum_add (sm f c')]; simp [add_mul])
    (fun a f c => by rw [smul_eq_mul, ← tsum_mul_left]; exact tsum_congr fun n => by simp; ring)
  have ct : ∀ f : V, ∃ C, ∀ c, ‖B f c‖ ≤ C * ‖c‖ := fun f => by
    obtain ⟨C, N, hf⟩ := hV f.1 f.2
    obtain ⟨K, hK⟩ := bd N
    exact ⟨_, hK f C hf⟩
  obtain ⟨M, hM⟩ := banach_steinhaus (g := fun n : ℕ => (B (H (s n))).mkContinuousOfExistsBound (ct _)) fun c => by
    obtain ⟨C, hC⟩ := hb (B.flip c) fun N => (bd N).elim fun K hK => ⟨_, fun f hf => hK f 1 (by simpa using hf) c⟩
    exact ⟨C, fun n => hC _ (hs n)⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max M 0)
  let c : ℕ →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (Pi.single n 1) 1 fun m => by
    by_cases e : m = n <;> simp [e]
  have c1 : ‖c‖ ≤ 1 := (BoundedContinuousFunction.norm_le zero_le_one).2 fun m => by by_cases e : m = n <;> simp [c, e]
  have e1 : ‖B (H (s n)) c‖ ≤ max M 0 :=
    (ContinuousLinearMap.le_of_opNorm_le _ ((hM n).trans (le_max_left M 0)) c).trans (mul_le_of_le_one_right (le_max_right _ _) c1)
  have e2 : B (H (s n)) c = w n * (H (s n)).1 (g n) :=
    (tsum_eq_single n fun m e => by simp [c, e]).trans (by simp [c])
  rw [e2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (w0 n).le] at e1
  have e3 : w n * (n * 2 ^ n * h (g n) ^ n) = n := by
    have := (h0 (g n)).ne'
    simp only [w, one_div, inv_pow]; field_simp
  linarith [mul_lt_mul_of_pos_left (hg n) (w0 n)]
