-- Prove2me | solution 1 for MarkdownReadjust.lemma_EC_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T23:26:13.130977+00:00
-- url     : https://prove2.me/submissions/bd44a9b9-d907-41d3-9d0a-f16ebdacf662

import Mathlib
import Definitions.hex_99.hex_bc.Def_MarkdownReadjust_Model
import Definitions.hex_ad.hex_3e.Def_MarkdownReadjust_rhoD
import Definitions.hex_39.hex_a9.Def_MarkdownReadjust_tgrid
import Definitions.hex_71.hex_2f.Def_MarkdownReadjust_eta
import Definitions.hex_88.hex_77.Def_MarkdownReadjust_seqPoissonLaw
import Definitions.hex_10.hex_f0.Def_MarkdownReadjust_hatLaw
import Definitions.hex_b6.hex_a1.Def_MarkdownReadjust_goodEvent
import Definitions.hex_b7.hex_ec.Def_MarkdownReadjust_InSetting

open MarkdownReadjust

theorem eqEC3_local (M : Model) (α : ℝ) (N x : ℕ) (τ : ℝ) (h : InSetting M α N x τ) :
    ∀ ω ∈ goodEvent M α N x τ, ∀ n : ℕ, n ≤ N →
      rhoHat M α N x τ (pathExt ω) n
          = rhoD M x τ - eta M.lam α x τ N n
            - ∑ m ∈ Finset.range n,
                DeltaHat M α N x τ (pathExt ω) m / (M.lam * (τ - tgrid x τ N (m + 1))) ∧
        0 < rhoHat M α N x τ (pathExt ω) n := by
  obtain ⟨hx, hτ, hN, -, -, hη0, -⟩ := h
  intro ω hω
  set w := pathExt ω
  set E : ℕ → ℝ := fun n => rhoD M x τ - eta M.lam α x τ N n
    - ∑ m ∈ Finset.range n, DeltaHat M α N x τ w m / (M.lam * (τ - tgrid x τ N (m + 1))) with hE
  have hacc : ∀ n, (procState M α N x τ (fun d _ => d) w n).2.1
      = ∑ m ∈ Finset.range n, DeltaHat M α N x τ w m / (M.lam * (τ - tgrid x τ N (m + 1))) := by
    intro n
    induction n with
    | zero => simp [procState]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      simp only [procState, DeltaHat, rhoHat, procRhoAt]
  have hfst : ∀ n, (procState M α N x τ (fun d _ => d) w (n + 1)).1 = rhoHat M α N x τ w n := by
    intro n; rfl
  have hproj : ∀ z : ℝ, z ∈ Set.Ioo (0 : ℝ) 1 → proj z = z := by
    intro z hz; simp only [proj]; rw [min_eq_left hz.2.le, max_eq_right hz.1.le]
  -- E 0 ∈ (0,1)
  have hE0 : E 0 ∈ Set.Ioo (0 : ℝ) 1 := by
    have hlt : rhoD M x τ < 1 := lt_of_le_of_lt (min_le_right _ _) M.rhoStar_mem.2
    have heta : 0 ≤ eta M.lam α x τ N 0 := by
      have hlog : 0 ≤ Real.log ((x : ℝ) + 1) := Real.log_nonneg (by linarith)
      unfold eta
      have : (0 : ℕ) < N := by omega
      simp only [this, if_true, Finset.range_zero, Finset.sum_empty, sub_zero]
      positivity
    simp only [hE, Finset.range_zero, Finset.sum_empty, sub_zero]
    exact ⟨by linarith, by linarith⟩
  have key : ∀ n, n ≤ N → rhoHat M α N x τ w n = E n := by
    intro n
    induction n with
    | zero =>
      intro _
      simp only [rhoHat, procRhoAt, procRho, if_true]
      have h0 := hproj _ hE0
      simpa [hE] using h0
    | succ n ih =>
      intro hn
      have ihn := ih (by omega)
      obtain ⟨h1, h2⟩ := hω (n + 1) (by omega) hn
      simp only [Nat.add_sub_cancel] at h1
      have hEn : E (n + 1) ∈ Set.Ioo (0 : ℝ) 1 := h2
      have hgt : E n < E (n + 1) := by
        simp only [hE, Finset.sum_range_succ]
        linarith
      simp only [rhoHat, procRhoAt, procRho, Nat.succ_ne_zero, if_false, hacc]
      rw [hfst, ihn, hproj _ hEn]
      exact max_eq_left hgt.le
  intro n hn
  refine ⟨key n hn, ?_⟩
  rw [key n hn]
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact hE0.1
  · exact (hω n hpos hn).2.1

theorem solution (M : Model) (α : ℝ) (N x : ℕ) (τ : ℝ) (h : InSetting M α N x τ) :
    ∀ ω ∈ goodEvent M α N x τ,
      (x : ℝ) - ∑ n ∈ Finset.range N, (pathExt ω n : ℝ)
          = ((x : ℝ) - M.lam * τ * rhoD M x τ)
            + M.lam * τ * ((x : ℝ) + 1) ^ (-(N : ℝ) / ((N : ℝ) + 2))
              * rhoHat M α N x τ (pathExt ω) N ∧
        0 ≤ (x : ℝ) - M.lam * τ * rhoD M x τ ∧
        0 < M.lam * τ * ((x : ℝ) + 1) ^ (-(N : ℝ) / ((N : ℝ) + 2))
              * rhoHat M α N x τ (pathExt ω) N := by
  intro ω hω
  have hEC3 := eqEC3_local M α N x τ h ω hω
  obtain ⟨hx, hτ, hN, -, -, -, -⟩ := h
  have hL := M.lam_pos
  set L := M.lam with hLdef
  set w := pathExt ω
  set t : ℕ → ℝ := fun n => tgrid x τ N n with ht
  set ρ : ℕ → ℝ := fun n => rhoHat M α N x τ w n with hρ
  set η : ℕ → ℝ := fun n => eta L α x τ N n with hη
  set d : ℕ → ℝ := fun m => t (m + 1) - t m with hd
  set r : ℕ → ℝ := fun k => Real.sqrt τ * Real.sqrt (d k) / (τ - t (k + 1)) with hr
  set S : ℕ → ℝ := fun n => ∑ k ∈ Finset.range n, r k with hS
  set c : ℝ := Real.log ((x : ℝ) + 1) ^ α / Real.sqrt (L * τ) with hc
  have hx1 : (1 : ℝ) < (x : ℝ) + 1 := by
    have : (1 : ℝ) ≤ x := by exact_mod_cast hx
    linarith
  have hgap : ∀ n, n ≤ N → 0 < τ - t n := by
    intro n hn
    simp only [ht, tgrid, hn, if_true]
    have : 0 < ((x : ℝ) + 1) ^ (-(n : ℝ) / ((N : ℝ) + 2)) := Real.rpow_pos_of_pos (by linarith) _
    nlinarith
  have htN : τ - t N = τ * ((x : ℝ) + 1) ^ (-(N : ℝ) / ((N : ℝ) + 2)) := by
    simp only [ht, tgrid, le_refl, if_true]; ring
  have ht0 : t 0 = 0 := by simp [ht, tgrid]
  have htN1 : t (N + 1) = τ := by simp [ht, tgrid]
  have hηlt : ∀ n, n < N → η n = c * (Real.sqrt τ / Real.sqrt (d n) - S n) := by
    intro n hn; simp only [hη, eta, hn, if_true, hc, hS, hr, hd, ht]
  have hηN : η N = c * (0 - S N) := by
    simp only [hη, eta, lt_irrefl, if_false, hc, hS, hr, hd, ht]
  -- G identity
  have hG : ∀ n, n ≤ N → (τ - t n) * S n + ∑ m ∈ Finset.range n, d m * S m
      = ∑ m ∈ Finset.range n, Real.sqrt τ * Real.sqrt (d m) := by
    intro n
    induction n with
    | zero => intro _; simp [hS]
    | succ n ih =>
      intro hn
      have ihn := ih (by omega)
      have hne : τ - t (n + 1) ≠ 0 := (hgap (n + 1) hn).ne'
      have hSs : S (n + 1) = S n + r n := by simp only [hS, Finset.sum_range_succ]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ihn, hSs]
      have hrn : (τ - t (n + 1)) * r n = Real.sqrt τ * Real.sqrt (d n) := by
        simp only [hr]; field_simp
      have hdn : d n = t (n + 1) - t n := rfl
      linear_combination hrn + (S n) * hdn - S n * hdn
  have hbr : (τ - t N) * η N + ∑ m ∈ Finset.range N, d m * η m = 0 := by
    have h1 : ∑ m ∈ Finset.range N, d m * η m
        = c * ∑ m ∈ Finset.range N, (Real.sqrt τ * Real.sqrt (d m) - d m * S m) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [hηlt m (Finset.mem_range.mp hm)]
      have : d m * (Real.sqrt τ / Real.sqrt (d m)) = Real.sqrt τ * Real.sqrt (d m) := by
        rw [mul_div_assoc', mul_comm, mul_div_assoc, Real.div_sqrt]
      linear_combination c * this
    rw [h1, hηN, Finset.sum_sub_distrib]
    have := hG N le_rfl
    linear_combination (-c) * this
  -- b invariant
  have hb : ∀ n, n ≤ N →
      L * (τ - t n) * ρ n + ∑ m ∈ Finset.range n, (w m : ℝ) + L * (τ - t n) * η n
        + L * ∑ m ∈ Finset.range n, d m * η m = L * τ * rhoD M x τ := by
    intro n
    induction n with
    | zero =>
      intro _
      have := (hEC3 0 (Nat.zero_le _)).1
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero] at this
      simp only [ht0, Finset.range_zero, Finset.sum_empty, hρ, hη, this]
      ring
    | succ n ih =>
      intro hn
      have ihn := ih (by omega)
      have e1 := (hEC3 n (by omega)).1
      have e2 := (hEC3 (n + 1) hn).1
      rw [Finset.sum_range_succ] at e2
      have hne : L * (τ - t (n + 1)) ≠ 0 := mul_ne_zero hL.ne' (hgap (n + 1) hn).ne'
      have hΔ : DeltaHat M α N x τ w n = (w n : ℝ) - L * d n * ρ n := rfl
      have hcan : L * (τ - t (n + 1)) * (DeltaHat M α N x τ w n / (L * (τ - t (n + 1))))
          = DeltaHat M α N x τ w n := mul_div_cancel₀ _ hne
      have hρ1 : ρ (n + 1) = ρ n + η n - η (n + 1)
          - DeltaHat M α N x τ w n / (L * (τ - t (n + 1))) := by
        simp only [hρ, hη]; rw [e1, e2]; ring
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ihn, hρ1]
      have hdn : d n = t (n + 1) - t n := rfl
      linear_combination -hcan - hΔ - (L * (η n + ρ n)) * hdn
  have hbN := hb N le_rfl
  have hpos := (hEC3 N le_rfl).2
  refine ⟨?_, ?_, ?_⟩
  · have : L * τ * ((x : ℝ) + 1) ^ (-(N : ℝ) / ((N : ℝ) + 2)) = L * (τ - t N) := by
      rw [htN]; ring
    rw [this]
    linear_combination -hbN + L * hbr
  · have hle : rhoD M x τ ≤ (x : ℝ) / (L * τ) := min_le_left _ _
    have hLτ : 0 < L * τ := mul_pos hL hτ
    rw [le_div_iff₀ hLτ] at hle
    linarith
  · have : 0 < ((x : ℝ) + 1) ^ (-(N : ℝ) / ((N : ℝ) + 2)) := Real.rpow_pos_of_pos (by linarith) _
    exact mul_pos (mul_pos (mul_pos hL hτ) this) hpos
