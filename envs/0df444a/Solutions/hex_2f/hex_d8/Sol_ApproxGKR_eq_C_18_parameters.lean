-- Prove2me | solution 1 for ApproxGKR.eq_C_18_parameters
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T18:09:50.627641+00:00
-- url     : https://prove2.me/submissions/e53c7741-6e48-4bed-8cf7-4a00980e1da5

import Mathlib
import Definitions.hex_55.hex_d9.Def_ApproxGKR_root
import Definitions.hex_15.hex_ad.Def_ApproxGKR_LayeredCircuit
import Definitions.hex_67.hex_4a.Def_ApproxGKR_E0
import Definitions.hex_46.hex_c2.Def_ApproxGKR_Delta0

open ApproxGKR

lemma approxGKR18_omega_subset {J N : ℕ} (hJ : 0 < J) (hN : 0 < N) (hJN : J ∣ N) :
    Omega J ⊆ Omega N := by
  intro z hz
  simp only [Omega, Finset.mem_image, Finset.mem_range] at hz ⊢
  obtain ⟨a, ha, rfl⟩ := hz
  obtain ⟨q, rfl⟩ := hJN
  have hq : 0 < q := Nat.pos_of_mul_pos_left hN
  refine ⟨a * q, Nat.mul_lt_mul_of_pos_right ha hq, ?_⟩
  simp only [root]
  congr 1
  have hJ' : (J : ℂ) ≠ 0 := by exact_mod_cast hJ.ne'
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  push_cast
  field_simp

lemma approxGKR18_pow_two_dvd {s c : ℕ} (h : 2 ^ s ≤ 2 ^ c) : 2 ^ s ∣ 2 ^ c :=
  Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by norm_num)).mp h)

lemma approxGKR18_scThr_le (h α Δ₀ c t : ℝ) (n : ℕ) (hh : 2 ≤ h) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hΔ : 0 ≤ Δ₀) (hc : 1 ≤ c) (ht : t ≤ c * Δ₀) :
    scThr h α Δ₀ t n ≤ (9 * h / α) ^ n * c * Δ₀ := by
  have hB : 1 ≤ 9 * h / α := by
    rw [le_div_iff₀ hα0]; nlinarith
  induction n with
  | zero => simpa [scThr] using ht
  | succ n ih =>
    rw [scThr, Function.iterate_succ_apply']
    rw [scThr] at ih
    have hc' : 1 ≤ (9 * h / α) ^ n * c := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) hc
    set c' := (9 * h / α) ^ n * c with hc'def
    have key : scStep h α Δ₀ ((scStep h α Δ₀)^[n] t) ≤ 7 * Δ₀ + h * (c' * Δ₀ + Δ₀) / α := by
      show 7 * Δ₀ + h * ((scStep h α Δ₀)^[n] t + Δ₀) / α ≤ _
      have : h * ((scStep h α Δ₀)^[n] t + Δ₀) ≤ h * (c' * Δ₀ + Δ₀) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith); linarith
      have := div_le_div_of_nonneg_right this hα0.le
      linarith
    refine key.trans ?_
    have e : (9 * h / α) ^ (n + 1) * c * Δ₀ = 9 * h * c' * Δ₀ / α := by
      rw [hc'def, pow_succ]; field_simp
    rw [e, le_div_iff₀ hα0]
    have e2 : (7 * Δ₀ + h * (c' * Δ₀ + Δ₀) / α) * α = 7 * Δ₀ * α + h * (c' * Δ₀ + Δ₀) := by
      field_simp
    rw [e2]
    have h1 : 7 * Δ₀ * α ≤ 7 * Δ₀ := by nlinarith
    have h2 : 0 ≤ (h * c' - 2) * Δ₀ := mul_nonneg (by nlinarith) hΔ
    have h4 : 0 ≤ h * ((c' - 1) * Δ₀) := mul_nonneg (by linarith) (mul_nonneg (by linarith) hΔ)
    nlinarith

lemma approxGKR18_Eback_le (C : LayeredCircuit) (K α β Δ₀ : ℝ) (hK : 0 ≤ K) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hΔ : 0 ≤ Δ₀) (s : ℕ) :
    Eback C K α β Δ₀ s ≤ 5 * (5 * (1 + K) / β) ^ s *
      (9 * (C.h : ℝ) / α) ^ (∑ j ∈ Finset.range s, C.ki (C.L - (j + 1))) * Δ₀ := by
  have hh : (2 : ℝ) ≤ C.h := by
    have : 2 ≤ C.h := by
      show 2 ≤ 2 ^ C.t
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ C.t := Nat.pow_le_pow_right (by norm_num) C.one_le_t
    exact_mod_cast this
  have hA : 1 ≤ 5 * (1 + K) / β := by rw [le_div_iff₀ hβ0]; nlinarith
  have hB : 1 ≤ 9 * (C.h : ℝ) / α := by rw [le_div_iff₀ hα0]; nlinarith
  induction s with
  | zero => simp [Eback]
  | succ s ih =>
    set c := 5 * (5 * (1 + K) / β) ^ s *
      (9 * (C.h : ℝ) / α) ^ (∑ j ∈ Finset.range s, C.ki (C.L - (j + 1))) with hcdef
    have hc : 1 ≤ c := by
      have := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := s) hA)
        (one_le_pow₀ (n := ∑ j ∈ Finset.range s, C.ki (C.L - (j + 1))) hB)
      rw [hcdef, mul_assoc]; nlinarith
    have hT : (K + 4) * Δ₀ + K * (Eback C K α β Δ₀ s + Δ₀) / β ≤
        (5 * (1 + K) / β * c) * Δ₀ := by
      have h1 : K * (Eback C K α β Δ₀ s + Δ₀) ≤ K * (c * Δ₀ + Δ₀) :=
        mul_le_mul_of_nonneg_left (by linarith) hK
      have h2 := div_le_div_of_nonneg_right h1 hβ0.le
      have h3 : (K + 4) * Δ₀ + K * (c * Δ₀ + Δ₀) / β ≤ 5 * (1 + K) / β * c * Δ₀ := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, add_div' _ _ _ hβ0.ne',
          div_le_div_iff_of_pos_right hβ0]
        have : (K + 4) * Δ₀ * β ≤ (K + 4) * Δ₀ := by
          have : 0 ≤ (K + 4) * Δ₀ := by positivity
          nlinarith
        have : 0 ≤ (c - 1) * Δ₀ := mul_nonneg (by linarith) hΔ
        have : 0 ≤ K * ((c - 1) * Δ₀) := mul_nonneg hK this
        nlinarith
      linarith
    have := approxGKR18_scThr_le (C.h : ℝ) α Δ₀ (5 * (1 + K) / β * c) _
      (C.ki (C.L - (s + 1))) hh hα0 hα1 hΔ (one_le_mul_of_one_le_of_one_le hA hc) hT
    rw [Eback]
    refine this.trans (le_of_eq ?_)
    rw [Finset.sum_range_succ, pow_add, hcdef, pow_succ]
    ring

theorem solution (C : LayeredCircuit) (δ : ℕ) (K ε Δ : ℝ) (hK : 0 ≤ K)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hΔ : 0 < Δ) :
    let D := C.Dpar δ
    let θ := theta ε C.k D C.L
    let α := θ ^ D
    let β := θ
    let N := Npar θ
    let Γ := Gamma C.L C.k C.h K α β
    let Δ₀ := Delta0 Γ Δ
    (C.k : ℝ) * D * (α ^ ((1 : ℝ) / D) + 1 / N) + C.L * (β + 1 / N) ≤ ε / 2 ∧
    C.h ≤ D + 1 ∧ D + 1 ≤ C.k * D ∧ 4 * C.k * D < N ∧
    ApproxGKR.Omega C.h ⊆ ApproxGKR.Omega N ∧
    (∀ J s : ℕ, J = 2 ^ s → J ≤ 2 * (D + 1) → ApproxGKR.Omega J ⊆ ApproxGKR.Omega N) ∧
    0 < Δ₀ ∧ Δ₀ ≤ 1 ∧ E0 C K α β Δ₀ ≤ Δ₀ * Γ ∧ Δ₀ * Γ ≤ Δ := by
  intro D θ α β N Γ Δ₀
  -- basic nat facts
  have hh2 : 2 ≤ C.h := by
    show 2 ≤ 2 ^ C.t
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ C.t := Nat.pow_le_pow_right (by norm_num) C.one_le_t
  have hD : D = δ + C.h - 1 := rfl
  have hD1 : 1 ≤ D := by omega
  have hk2 : 2 ≤ C.k := by
    have h0 : 0 ∈ Finset.range C.L := Finset.mem_range.mpr C.one_le_L
    have := Finset.single_le_sum (f := fun i => C.ki i) (fun i _ => Nat.zero_le _) h0
    have hm1 : 1 ≤ C.m (0 + 1) := C.one_le_m 1 le_rfl C.one_le_L
    simp only [LayeredCircuit.k]
    simp only [LayeredCircuit.ki] at this ⊢
    omega
  have hP : (0 : ℝ) < (C.k : ℝ) * D + C.L := by
    have : (1 : ℝ) ≤ C.L := by exact_mod_cast C.one_le_L
    positivity
  have hθ : θ = ε / (4 * ((C.k : ℝ) * D + C.L)) := rfl
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one (by positivity)]
    have : (1 : ℝ) ≤ C.L := by exact_mod_cast C.one_le_L
    have : (0 : ℝ) ≤ C.k * D := by positivity
    linarith
  have hNθ : 1 / θ ≤ (N : ℝ) := by
    have h1 : 1 / θ ≤ (⌈1 / θ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ⌈1 / θ⌉₊ ≤ N := Nat.le_pow_clog (by norm_num) _
    exact h1.trans (by exact_mod_cast h2)
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hNθ
  have hinvN : 1 / (N : ℝ) ≤ θ := by
    rw [div_le_iff₀ hNpos]; rw [div_le_iff₀ hθ0] at hNθ; linarith
  have hN4 : 4 * C.k * D < N := by
    have e : 1 / θ = 4 * ((C.k : ℝ) * D + C.L) / ε := by rw [hθ]; field_simp
    have : (4 * C.k * D : ℝ) < N := by
      rw [e] at hNθ
      have h3 : 4 * ((C.k : ℝ) * D + C.L) < 4 * ((C.k : ℝ) * D + C.L) / ε := by
        rw [lt_div_iff₀ hε0]; nlinarith
      have : (1 : ℝ) ≤ C.L := by exact_mod_cast C.one_le_L
      linarith
    exact_mod_cast this
  have hNdef : N = 2 ^ Nat.clog 2 ⌈1 / θ⌉₊ := rfl
  have hNpos' : 0 < N := by exact_mod_cast hNpos
  have hα0 : 0 < α := pow_pos hθ0 D
  have hα1 : α ≤ 1 := pow_le_one₀ hθ0.le hθ1
  have hΓ : Γ = 6 * (5 * (1 + K) / β) ^ C.L * (9 * (C.h : ℝ) / α) ^ C.k := rfl
  have hΓ0 : 0 < Γ := by rw [hΓ]; positivity
  have hΔ₀ : Δ₀ = (2 : ℝ) ^ (-(max 0 ⌈Real.logb 2 (Γ / Δ)⌉)) := rfl
  have hhD : C.h ≤ D + 1 := by omega
  have hDk : D + 1 ≤ C.k * D := by nlinarith
  have hhN : C.h ≤ N := by nlinarith
  have h2N : 2 * (D + 1) ≤ N := by nlinarith
  refine ⟨?_, hhD, hDk, hN4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (C.16) bound
    have hαr : α ^ ((1 : ℝ) / D) = θ := by
      rw [one_div]
      exact Real.pow_rpow_inv_natCast hθ0.le (by omega)
    rw [hαr]
    have hkD : (0 : ℝ) ≤ C.k * D := by positivity
    have hL : (0 : ℝ) ≤ C.L := by positivity
    have e : ε / 2 = 2 * θ * ((C.k : ℝ) * D + C.L) := by rw [hθ]; field_simp; ring
    rw [e]
    have : (C.k : ℝ) * D * (θ + 1 / N) ≤ C.k * D * (2 * θ) :=
      mul_le_mul_of_nonneg_left (by linarith) hkD
    have : (C.L : ℝ) * (θ + 1 / N) ≤ C.L * (2 * θ) :=
      mul_le_mul_of_nonneg_left (by linarith) hL
    show (C.k : ℝ) * D * (θ + 1 / N) + C.L * (θ + 1 / N) ≤ _
    nlinarith
  · apply approxGKR18_omega_subset (by omega) hNpos'
    show 2 ^ C.t ∣ N
    rw [hNdef]; apply approxGKR18_pow_two_dvd
    rw [← hNdef]; exact hhN
  · intro J s hJ hJle
    apply approxGKR18_omega_subset (by rw [hJ]; positivity) hNpos'
    rw [hJ, hNdef]; apply approxGKR18_pow_two_dvd
    rw [← hNdef, ← hJ]; exact hJle.trans h2N
  · rw [hΔ₀]; positivity
  · rw [hΔ₀]; exact zpow_le_one_of_nonpos₀ (by norm_num) (by simp)
  · have := approxGKR18_Eback_le C K α β Δ₀ hK hα0 hα1 hθ0 hθ1
      (by rw [hΔ₀]; positivity) C.L
    have hsum : ∑ j ∈ Finset.range C.L, C.ki (C.L - (j + 1)) = C.k := by
      rw [LayeredCircuit.k, ← Finset.sum_range_reflect]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      congr 1
      omega
    rw [hsum] at this
    show Eback C K α β Δ₀ C.L ≤ _
    refine this.trans ?_
    rw [hΓ]
    have : 0 ≤ (5 * (1 + K) / β) ^ C.L * (9 * (C.h : ℝ) / α) ^ C.k * Δ₀ := by
      have : 0 ≤ Δ₀ := by rw [hΔ₀]; positivity
      have : 0 < β := hθ0
      positivity
    nlinarith
  · set c := max 0 ⌈Real.logb 2 (Γ / Δ)⌉ with hc
    have hle : Γ / Δ ≤ (2 : ℝ) ^ c := by
      have hpos : 0 < Γ / Δ := div_pos hΓ0 hΔ
      calc Γ / Δ = (2 : ℝ) ^ (Real.logb 2 (Γ / Δ)) := (Real.rpow_logb (by norm_num)
              (by norm_num) hpos).symm
        _ ≤ (2 : ℝ) ^ ((c : ℤ) : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have h1 := Int.le_ceil (Real.logb 2 (Γ / Δ))
          have h2 : ⌈Real.logb 2 (Γ / Δ)⌉ ≤ c := le_max_right _ _
          have h3 : ((⌈Real.logb 2 (Γ / Δ)⌉ : ℤ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast h2
          linarith
        _ = (2 : ℝ) ^ c := Real.rpow_intCast _ _
    rw [hΔ₀, zpow_neg, inv_mul_eq_div, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hΔ] at hle
    linarith
