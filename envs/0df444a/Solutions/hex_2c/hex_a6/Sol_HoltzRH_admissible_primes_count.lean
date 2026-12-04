-- Prove2me | solution 1 for HoltzRH.admissible_primes_count
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-04T19:05:17.821161+00:00
-- url     : https://prove2.me/submissions/afe02410-79de-4922-8443-4be4543da312

import Mathlib
import Definitions.hex_bb.hex_cc.Def_HoltzRH
import Theorems.hex_49.hex_f1.Thm_SWPort_Davenport_siegel_walfisz_ap

/-! Admissible primes `d ≡ 9239 (mod 18480)` in `(Z, 2Z]` number at least `c Z / log Z`,
for large `Z`. Proof: Siegel–Walfisz (`SWPort.Davenport.siegel_walfisz_ap`) for
`ψ(N; 18480, 9239)` at `N = ⌊2Z⌋+1` and `N = ⌊Z⌋+1`, plus Mathlib's Chebyshev bound
`ψ(x) - θ(x) ≤ C₀ √x` for the prime-power contribution. -/

namespace HoltzRHCount

open Finset Filter

theorem key (Z : ℝ) (hZ : 1 ≤ Z) :
    SWPort.Davenport.psiAP (⌊2 * Z⌋₊ + 1) 18480 9239
        - SWPort.Davenport.psiAP (⌊Z⌋₊ + 1) 18480 9239
      ≤ Real.log (2 * Z) *
          ({d : ℕ | Z < d ∧ (d : ℝ) ≤ 2 * Z ∧ HoltzRH.IsAdmissible d}.ncard : ℝ)
        + (Chebyshev.psi (2 * Z) - Chebyshev.theta (2 * Z)) := by
  have hZ0 : (0 : ℝ) ≤ Z := by linarith
  have h2Z0 : (0 : ℝ) ≤ 2 * Z := by linarith
  have hle : ⌊Z⌋₊ + 1 ≤ ⌊2 * Z⌋₊ + 1 := by
    have : ⌊Z⌋₊ ≤ ⌊2 * Z⌋₊ := Nat.floor_mono (by linarith)
    omega
  set S := Ico (⌊Z⌋₊ + 1) (⌊2 * Z⌋₊ + 1) with hS
  have memS : ∀ n : ℕ, n ∈ S ↔ Z < n ∧ (n : ℝ) ≤ 2 * Z := by
    intro n
    rw [hS, mem_Ico, Nat.add_one_le_iff, Nat.lt_add_one_iff, Nat.floor_lt hZ0,
      Nat.le_floor_iff h2Z0]
  have hset : {d : ℕ | Z < d ∧ (d : ℝ) ≤ 2 * Z ∧ HoltzRH.IsAdmissible d}
      = ↑(S.filter (fun n => n.Prime ∧ n % 18480 = 9239)) := by
    ext n
    simp only [Set.mem_ofPred_eq, coe_filter, memS, HoltzRH.IsAdmissible, HoltzRH.Q]
    tauto
  rw [hset, Set.ncard_coe_finset]
  unfold SWPort.Davenport.psiAP
  rw [← Finset.sum_Ico_eq_sub _ hle, Chebyshev.psi_sub_theta_eq_sum_not_prime]
  have hlog2Z : 0 ≤ Real.log (2 * Z) := Real.log_nonneg (by linarith)
  calc _
      ≤ ∑ n ∈ S, ((if (n.Prime ∧ n % 18480 = 9239) then Real.log (2 * Z) else 0)
          + (if ¬ n.Prime then (ArithmeticFunction.vonMangoldt n : ℝ) else 0)) := by
        apply sum_le_sum
        intro n hn
        have hΛ : (0 : ℝ) ≤ ArithmeticFunction.vonMangoldt n :=
          ArithmeticFunction.vonMangoldt_nonneg
        simp only [ZMod.natCast_eq_natCast_iff']
        by_cases hc : n % 18480 = 9239
        · rw [if_pos (by simpa using hc)]
          by_cases hp : n.Prime
          · have hn' := (memS n).1 hn
            rw [if_pos ⟨hp, hc⟩, if_neg (not_not.2 hp),
              ArithmeticFunction.vonMangoldt_apply_prime hp]
            have : (0 : ℝ) < n := by exact_mod_cast hp.pos
            have := Real.log_le_log this hn'.2
            linarith
          · rw [if_neg (fun h => hp h.1), if_pos hp]
            linarith
        · rw [if_neg (by simpa using hc)]
          have h1 : (0 : ℝ) ≤ (if (n.Prime ∧ n % 18480 = 9239) then Real.log (2 * Z) else 0) := by
            split_ifs <;> linarith
          have h2 : (0 : ℝ) ≤ (if ¬ n.Prime then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) := by
            split_ifs <;> linarith
          linarith
    _ = Real.log (2 * Z) * ((S.filter (fun n => n.Prime ∧ n % 18480 = 9239)).card : ℝ)
          + ∑ n ∈ S with ¬ n.Prime, (ArithmeticFunction.vonMangoldt n : ℝ) := by
        rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ Real.log (2 * Z) * ((S.filter (fun n => n.Prime ∧ n % 18480 = 9239)).card : ℝ)
          + ∑ n ∈ Ioc 0 ⌊2 * Z⌋₊ with ¬ n.Prime, (ArithmeticFunction.vonMangoldt n : ℝ) := by
        gcongr
        intro n hn
        rw [hS, mem_Ico] at hn
        rw [mem_Ioc]
        omega

theorem final (φ Z cnt ψ1 ψ2 N₁ N₂ e : ℝ) (hφ : 0 < φ) (hZ8 : 8 ≤ Z)
    (hlogZpos : 0 < Real.log Z) (hcnt0 : 0 ≤ cnt) (hN₁hi : N₁ ≤ Z + 1) (hN₂lo : 2 * Z < N₂)
    (hS1 : ψ1 - N₁ / φ ≤ Z / (16 * φ)) (hS2 : -(Z / (16 * φ)) ≤ ψ2 - N₂ / φ)
    (hkey : ψ2 - ψ1 ≤ Real.log (2 * Z) * cnt + e) (he : e ≤ Z / (8 * φ)) :
    1 / (4 * φ) * Z / Real.log Z ≤ cnt := by
  have hZ0 : 0 < Z := by linarith
  have hdiff : (Z - 1) / φ ≤ N₂ / φ - N₁ / φ := by
    rw [← sub_div]; exact (div_le_div_iff_of_pos_right hφ).2 (by linarith)
  have hone : 1 / φ ≤ Z / (8 * φ) := by
    rw [div_le_div_iff₀ hφ (by linarith)]; nlinarith
  have hZφ : Z / (8 * φ) = (Z / φ) / 8 := by field_simp
  have hZφ16 : Z / (16 * φ) = (Z / φ) / 16 := by field_simp
  have hZ1 : (Z - 1) / φ = Z / φ - 1 / φ := by ring
  have hlower : Z / φ / 2 ≤ Real.log (2 * Z) * cnt := by
    rw [hZφ] at hone he
    rw [hZφ16] at hS1 hS2
    have hZφpos : 0 < Z / φ := div_pos hZ0 hφ
    linarith
  have hlog2 : Real.log (2 * Z) ≤ 2 * Real.log Z := by
    rw [← Real.log_rpow hZ0, Real.rpow_two]
    apply Real.log_le_log (by positivity); nlinarith
  have h3 : Z / φ / 2 ≤ 2 * Real.log Z * cnt :=
    hlower.trans (mul_le_mul_of_nonneg_right hlog2 hcnt0)
  rw [div_le_iff₀ hlogZpos]
  have he' : 1 / (4 * φ) * Z = (Z / φ / 2) / 2 := by field_simp; ring
  rw [he']; linarith

theorem main :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ Z : ℝ in Filter.atTop,
      c * Z / Real.log Z ≤
        ({d : ℕ | Z < d ∧ (d : ℝ) ≤ 2 * Z ∧ HoltzRH.IsAdmissible d}.ncard : ℝ) := by
  obtain ⟨c, C, hc, hC, hSW⟩ := SWPort.Davenport.siegel_walfisz_ap 1 one_pos
  obtain ⟨C₀, hC₀⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  set φ : ℝ := (Nat.totient 18480 : ℝ) with hφdef
  have hφ : 0 < φ := by
    rw [hφdef]; exact_mod_cast Nat.totient_pos.2 (by norm_num)
  have hcop : Nat.Coprime 9239 18480 := by norm_num
  set δ : ℝ := 1 / (48 * C * φ) with hδdef
  have hδ : 0 < δ := by positivity
  set K : ℝ := 16 * φ * (|C₀| + 1) with hKdef
  have hexp : Tendsto (fun Z : ℝ => Real.exp (-c * Real.sqrt (Real.log Z))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      ((Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).const_mul_atTop_of_neg
        (by linarith))
  refine ⟨1 / (4 * φ), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (8 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (18480 : ℝ),
    hexp.eventually (Iic_mem_nhds hδ),
    Real.tendsto_sqrt_atTop.eventually_ge_atTop K] with Z hZ8 hlogZ hexpZ hsq
  have hZ0 : (0 : ℝ) < Z := by linarith
  have hlogZpos : 0 < Real.log Z := by linarith
  -- the two naturals
  set N₁ : ℕ := ⌊Z⌋₊ + 1 with hN₁
  set N₂ : ℕ := ⌊2 * Z⌋₊ + 1 with hN₂
  have hN₁lo : Z < (N₁ : ℝ) := by rw [hN₁]; push_cast; exact Nat.lt_floor_add_one Z
  have hN₁hi : (N₁ : ℝ) ≤ Z + 1 := by
    rw [hN₁]; push_cast; linarith [Nat.floor_le hZ0.le]
  have hN₂lo : 2 * Z < (N₂ : ℝ) := by rw [hN₂]; push_cast; exact Nat.lt_floor_add_one (2 * Z)
  have hN₂hi : (N₂ : ℝ) ≤ 2 * Z + 1 := by
    rw [hN₂]; push_cast; linarith [Nat.floor_le (by linarith : (0 : ℝ) ≤ 2 * Z)]
  -- Siegel–Walfisz at N₁ and N₂
  have hSWN : ∀ N : ℕ, Z < (N : ℝ) → (N : ℝ) ≤ 2 * Z + 1 →
      |SWPort.Davenport.psiAP N 18480 9239 - (N : ℝ) / φ| ≤ Z / (16 * φ) := by
    intro N hlo hhi
    have hN2 : 2 ≤ N := by
      have : (2 : ℝ) ≤ N := by linarith
      exact_mod_cast this
    have hlogN : Real.log Z ≤ Real.log N := Real.log_le_log hZ0 hlo.le
    have hq : ((18480 : ℕ) : ℝ) ≤ Real.log N ^ (1 : ℝ) := by
      rw [Real.rpow_one]; push_cast; linarith
    have h := hSW N 18480 9239 hN2 (by norm_num) hq hcop
    have hE : Real.exp (-c * Real.sqrt (Real.log N)) ≤ δ := by
      refine le_trans ?_ hexpZ
      apply Real.exp_le_exp.2
      have := Real.sqrt_le_sqrt hlogN
      nlinarith
    have hNpos : (0 : ℝ) ≤ N := by linarith
    have h1 : C * N * Real.exp (-c * Real.sqrt (Real.log N)) ≤ C * (3 * Z) * δ := by
      have hexp0 := Real.exp_pos (-c * Real.sqrt (Real.log N))
      have : (N : ℝ) ≤ 3 * Z := by linarith
      calc C * N * Real.exp (-c * Real.sqrt (Real.log N)) ≤ C * (3 * Z) * Real.exp (-c * Real.sqrt (Real.log N)) := by gcongr
        _ ≤ C * (3 * Z) * δ := by gcongr
    have h2 : C * (3 * Z) * δ = Z / (16 * φ) := by
      rw [hδdef]; field_simp; ring
    linarith
  have hS1 := hSWN N₁ hN₁lo (by linarith)
  have hS2 := hSWN N₂ (by linarith) hN₂hi
  rw [abs_le] at hS1 hS2
  -- the key upper bound
  have hkey := key Z (by linarith)
  rw [← hN₁, ← hN₂] at hkey
  have hpt := hC₀ (2 * Z)
  -- bound C₀ √(2Z) ≤ Z / (8 φ)
  have hsqrtZ : Real.sqrt Z * Real.sqrt Z = Z := Real.mul_self_sqrt hZ0.le
  have hsqrt2 : Real.sqrt (2 * Z) = Real.sqrt 2 * Real.sqrt Z := by
    rw [Real.sqrt_mul (by norm_num)]
  have hsqrt2le : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsqZ0 : 0 ≤ Real.sqrt Z := Real.sqrt_nonneg Z
  have hCsq : C₀ * Real.sqrt (2 * Z) ≤ Z / (8 * φ) := by
    rw [hsqrt2]
    have hK' : 16 * φ * (|C₀| + 1) ≤ Real.sqrt Z := hsq
    have hA : C₀ * (Real.sqrt 2 * Real.sqrt Z) ≤ |C₀| * 2 * Real.sqrt Z := by
      have h1 : C₀ * Real.sqrt 2 ≤ |C₀| * 2 := by
        calc C₀ * Real.sqrt 2 ≤ |C₀| * Real.sqrt 2 := by
              gcongr; exact le_abs_self C₀
          _ ≤ |C₀| * 2 := by gcongr
      nlinarith
    have hB : |C₀| * 2 * Real.sqrt Z ≤ Z / (8 * φ) := by
      rw [le_div_iff₀ (by positivity)]
      have h0 : 0 ≤ |C₀| := abs_nonneg C₀
      have h1 : 16 * φ * |C₀| ≤ Real.sqrt Z := by nlinarith
      have h2 := mul_le_mul_of_nonneg_right h1 hsqZ0
      calc |C₀| * 2 * Real.sqrt Z * (8 * φ) = 16 * φ * |C₀| * Real.sqrt Z := by ring
        _ ≤ Real.sqrt Z * Real.sqrt Z := h2
        _ = Z := hsqrtZ
    linarith
  exact final φ Z _ _ _ _ _ _ hφ hZ8 hlogZpos (Nat.cast_nonneg _) hN₁hi hN₂lo hS1.2 hS2.1 hkey
    (hpt.trans hCsq)

end HoltzRHCount

theorem solution : ∃ c : ℝ, 0 < c ∧ ∀ᶠ Z : ℝ in Filter.atTop, c * Z / Real.log Z ≤
    ({d : ℕ | Z < d ∧ (d : ℝ) ≤ 2 * Z ∧ HoltzRH.IsAdmissible d}.ncard : ℝ) :=
  HoltzRHCount.main
