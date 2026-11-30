-- Prove2me | solution 1 for LeeYangGap.SpectralGap.correlation_decay
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:32:32.846408+00:00
-- url     : https://prove2.me/submissions/ae648523-31a2-4fbd-bfbe-fb4f0d31ce46

import Mathlib
import Definitions.hex_47.hex_9a.Def_LeeYangGap_SpectralGap_LYTools
import Theorems.hex_a1.hex_09.Thm_LeeYangGap_SpectralGap_trotter_correlation_decay
import Theorems.hex_f6.hex_d9.Thm_LeeYangGap_SpectralGap_trotter_comparison
import Theorems.hex_8f.hex_1c.Thm_LeeYangGap_SpectralGap_moment_bounds
import Theorems.hex_de.hex_40.Thm_LeeYangGap_SpectralGap_connected_lipschitz
import Theorems.hex_62.hex_8e.Thm_LeeYangGap_SpectralGap_field_basic
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section
open LeeYangGap.SpectralGap

set_option maxHeartbeats 1000000 in
theorem solution {n : ℕ} (hn : 0 < n) (B : System n) (hLY : IsLeeYang B)
    (h : ℝ) (hh : 0 < h) (β : ℝ) (hβ : 0 < β) (S : Finset (Fin n)) (hS : S.Nonempty) (t : ℝ) (ht : 0 ≤ t) (htβ : t ≤ β) :
    ‖connected B h β S t‖ ≤ decayK B h β * Real.exp (-(h/2) * min t (β-t)) := by
  have hW : 0 ≤ weight B := ((field_basic B h).2 hLY).1
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set τ := min t (β - t) with hτdef
  set Γ := gamma B h with hΓdef
  set G := decayG B h β with hGdef
  set Cs := cStar B β with hCsdef
  set CT := cT B h β with hCTdef
  have hΓpos : 0 < Γ := by
    simp only [hΓdef, gamma]; have := mul_pos (by linarith : (0:ℝ) < n) hh; linarith
  have hCTnn : 0 ≤ CT := by simp only [hCTdef, cT]; positivity
  have hGCT : 2 * CT ≤ G := by
    simp only [hGdef, decayG, ← hCTdef, ← hΓdef]
    have := le_max_left (max CT Γ) (max h 1); have := le_max_left CT Γ; linarith
  have hGΓ : 2 * Γ ≤ G := by
    simp only [hGdef, decayG, ← hCTdef, ← hΓdef]
    have := le_max_left (max CT Γ) (max h 1); have := le_max_right CT Γ; linarith
  have hGh : 2 * h ≤ G := by
    simp only [hGdef, decayG, ← hCTdef, ← hΓdef]
    have := le_max_right (max CT Γ) (max h 1); have := le_max_left h 1; linarith
  have hG2 : 2 ≤ G := by
    simp only [hGdef, decayG, ← hCTdef, ← hΓdef]
    have := le_max_right (max CT Γ) (max h 1); have := le_max_right h 1; linarith
  have hGpos : 0 < G := by linarith
  have hCs1 : 1 ≤ Cs := by simp only [hCsdef, cStar]; exact le_max_of_le_left hnR
  have hK : decayK B h β = 256 * Cs * G / h + 2 := rfl
  have hKbig : 1 ≤ 256 * Cs * G / h := by
    rw [le_div_iff₀ hh]; nlinarith
  have hτ0 : 0 ≤ τ := le_min ht (by linarith)
  have hτt : τ ≤ t := min_le_left _ _
  have hτt' : τ ≤ β - t := min_le_right _ _
  clear_value τ Γ G Cs CT
  -- crude bound |f| ≤ 2
  obtain ⟨hm1, htp1, -, -⟩ := moment_bounds hn B hLY h hh β hβ S hS 1 le_rfl
  have hf2 : ∀ s, 0 ≤ s → s ≤ β → ‖connected B h β S s‖ ≤ 2 := by
    intro s hs hsβ
    unfold connected
    calc _ ≤ ‖twoPoint (fieldHamiltonian B h) (zProduct S) (zProduct S) β s‖ +
          ‖(mean (fieldHamiltonian B h) (zProduct S) β) ^ 2‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by
          gcongr
          · exact htp1 s hs hsβ
          · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hm1
      _ = 2 := by norm_num
  set e := Real.exp (-(h / 2) * τ) with hedef
  have he0 : 0 < e := Real.exp_pos _
  rw [hK]
  by_cases hsmall : τ < 1 / G
  · -- short separations
    have hx : (h / 2) * τ ≤ 1 / 4 := by
      have : τ * G < 1 := by rwa [lt_div_iff₀ hGpos] at hsmall
      nlinarith
    have he : 3 / 4 ≤ e := by
      have := Real.add_one_le_exp (-(h / 2) * τ); rw [← hedef] at this; linarith
    calc ‖connected B h β S t‖ ≤ 2 := hf2 t ht htβ
      _ ≤ (256 * Cs * G / h + 2) * e := by nlinarith
  push Not at hsmall
  -- adaptive Trotter number
  set E := Real.exp (h * τ / 2) with hEdef
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hEe : E * e = 1 := by
    rw [hEdef, hedef, ← Real.exp_add]; ring_nf; simp
  have hβG : 2 ≤ β * G := by
    have h1 : 1 ≤ τ * G := by rwa [div_le_iff₀ hGpos] at hsmall
    have : 2 * τ ≤ β := by linarith
    nlinarith
  set X := β * G * E with hXdef
  have hX2 : 2 ≤ X := by nlinarith
  set M := ⌈X⌉₊ with hMdef
  have hMX : X ≤ M := Nat.le_ceil X
  have hMX1 : (M : ℝ) < X + 1 := Nat.ceil_lt_add_one (by linarith)
  clear_value M X E
  have hM2 : 2 ≤ M := by exact_mod_cast (show (2:ℝ) ≤ M by linarith)
  have hMpos : (0 : ℝ) < M := by linarith
  set ε := stepSize β M with hεdef
  have hεeq : ε = β / M := rfl
  have hεpos : 0 < ε := by rw [hεeq]; positivity
  have hβM : β = M * ε := by rw [hεeq]; field_simp
  clear_value ε
  have hεup : ε * G * E ≤ 1 := by
    rw [hεeq, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_one hMpos]; linarith
  have hεlo : 1 ≤ 2 * ε * G * E := by
    have : X + 1 ≤ 2 * X := by linarith
    rw [hεeq]
    have h2 : (M : ℝ) ≤ 2 * X := by linarith
    rw [show 2 * (β / M) * G * E = 2 * X / M by rw [hXdef]; ring, le_div_iff₀ hMpos]; linarith
  have hεG : ε * G ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hE1 (mul_pos hεpos hGpos).le
    linarith
  have hεe : ε * G ≤ e := by
    have := mul_le_mul_of_nonneg_right hεup he0.le
    rw [mul_assoc (ε * G), hEe] at this; linarith
  -- smallness
  have hεh : ε * h ≤ 2 := by
    have := mul_le_mul_of_nonneg_left hGh hεpos.le; linarith
  have hεΓ : ε * Γ ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hGΓ hεpos.le; linarith
  have hεCT : CT * ε ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hGCT hεpos.le; linarith
  -- rounding
  set k := ⌊t / ε + 1 / 2⌋₊ with hkdef
  have hεt : ε ≤ t := by
    have : ε ≤ 1 / G := by rw [le_div_iff₀ hGpos]; linarith
    linarith
  have hεt' : ε ≤ β - t := by
    have : ε ≤ 1 / G := by rw [le_div_iff₀ hGpos]; linarith
    linarith
  have htε : 1 ≤ t / ε := by rw [le_div_iff₀ hεpos]; linarith
  have hk1 : 1 ≤ k := Nat.le_floor (by push_cast; linarith)
  have hkM : k < M := by
    apply (Nat.floor_lt (by positivity)).2
    have : t / ε ≤ (M : ℝ) - 1 := by
      rw [div_le_iff₀ hεpos]; nlinarith
    linarith
  have hkle : (k : ℝ) ≤ t / ε + 1 / 2 := Nat.floor_le (by positivity)
  have hkgt : t / ε + 1 / 2 < k + 1 := Nat.lt_floor_add_one _
  clear_value k
  have hround1 : (k : ℝ) * ε ≤ t + ε / 2 := by
    have := mul_le_mul_of_nonneg_right hkle hεpos.le
    rw [add_mul, div_mul_cancel₀ _ hεpos.ne'] at this; linarith
  have hround2 : t - ε / 2 < (k : ℝ) * ε := by
    have := mul_lt_mul_of_pos_right hkgt hεpos
    rw [add_mul, add_mul, div_mul_cancel₀ _ hεpos.ne'] at this; linarith
  have hkε0 : 0 ≤ (k : ℝ) * ε := by positivity
  have hkεβ : (k : ℝ) * ε ≤ β := by
    have : (k : ℝ) ≤ M := by exact_mod_cast hkM.le
    rw [hβM]; exact mul_le_mul_of_nonneg_right this hεpos.le
  -- term 1
  have T1 : ‖connected B h β S t - connected B h β S (k * ε)‖ ≤ e / 2 := by
    have := connected_lipschitz B hLY h hh.le β hβ S t (k * ε) ht htβ hkε0 hkεβ
    rw [← hΓdef] at this
    have habs : |t - k * ε| ≤ ε / 2 := by rw [abs_le]; constructor <;> linarith
    calc _ ≤ 2 * Γ * |t - k * ε| := this
      _ ≤ 2 * Γ * (ε / 2) := by gcongr
      _ = Γ * ε := by ring
      _ ≤ e / 2 := by
          have := mul_le_mul_of_nonneg_left hGΓ hεpos.le; linarith only [this, hεe]
  -- term 2
  have T2 : ‖connected B h β S (k * ε) - trotterConnected B h β M S k‖ ≤ e / 2 := by
    have := trotter_comparison hn B hLY h hh β hβ S hS M hM2 k hk1 hkM
      (by rw [← hεdef, ← hΓdef]; exact hεΓ) (by rw [← hεdef, ← hCTdef]; exact hεCT)
    rw [← hεdef, ← hCTdef] at this
    calc _ ≤ CT * ε := this
      _ ≤ e / 2 := by
          have := mul_le_mul_of_nonneg_left hGCT hεpos.le; linarith only [this, hεe]
  -- term 3
  have T3 : ‖trotterConnected B h β M S k‖ ≤ 256 * Cs * G / h * e := by
    have := trotter_correlation_decay hn B hLY h hh β hβ S hS M hM2 k hk1 hkM
      (by rw [← hεdef]; exact hεh)
    rw [← hεdef, ← hCsdef] at this
    have hd : τ ≤ ε * (layerDistance M k : ℝ) := by
      unfold layerDistance
      have hMk : ((M - k : ℕ) : ℝ) = M - k := by rw [Nat.cast_sub hkM.le]
      push_cast [hMk]
      rcases min_cases (k : ℝ) ((M : ℝ) - k) with ⟨hmin, -⟩ | ⟨hmin, -⟩
      · rw [hmin, mul_add, mul_one, mul_comm]; linarith only [hround2, hτt, hεpos]
      · rw [hmin, mul_add, mul_sub, mul_one, mul_comm ε (M:ℝ), ← hβM, mul_comm ε]
        linarith only [hround1, hτt', hεpos]
    have hexp : Real.exp (-ε * h * (layerDistance M k : ℝ)) ≤ e * e := by
      rw [hedef, ← Real.exp_add]; apply Real.exp_le_exp.2
      have := mul_le_mul_of_nonneg_left hd hh.le
      linarith only [this, show -ε * h * (layerDistance M k : ℝ) = -(h * (ε * (layerDistance M k : ℝ))) by ring]
    have hinv : 1 / (ε * h) ≤ 2 * G * E / h := by
      rw [div_le_div_iff₀ (by positivity) hh]
      have := mul_le_mul_of_nonneg_right hεlo hh.le
      linarith only [this, show 2 * G * E * (ε * h) = 2 * ε * G * E * h by ring]
    have hCs0 : 0 ≤ 128 * Cs := by linarith only [hCs1]
    have hGE : 0 ≤ 2 * G * E := by
      have h1 : 0 ≤ 2 * G := by linarith only [hGpos]
      exact mul_nonneg h1 (by linarith only [hE1])
    have h2 : 0 ≤ 128 * Cs * (2 * G * E / h) := mul_nonneg hCs0 (div_nonneg hGE hh.le)
    have hA : 128 * Cs / (ε * h) = 128 * Cs * (1 / (ε * h)) := by ring
    have hB : 128 * Cs * (1 / (ε * h)) * Real.exp (-ε * h * (layerDistance M k : ℝ))
        ≤ 128 * Cs * (2 * G * E / h) * (e * e) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hinv hCs0) hexp (Real.exp_pos _).le h2
    have hC : 128 * Cs * (2 * G * E / h) * (e * e) = 256 * Cs * G / h * ((E * e) * e) := by ring
    rw [hEe, one_mul] at hC
    rw [hA] at this
    exact this.trans (hB.trans hC.le)
  calc ‖connected B h β S t‖
      ≤ ‖connected B h β S t - connected B h β S (k * ε)‖ +
        ‖connected B h β S (k * ε) - trotterConnected B h β M S k‖ +
        ‖trotterConnected B h β M S k‖ := by
          have hsplit : connected B h β S t =
              (connected B h β S t - connected B h β S (k * ε)) +
              (connected B h β S (k * ε) - trotterConnected B h β M S k) +
              trotterConnected B h β M S k := by ring
          calc ‖connected B h β S t‖ = ‖(connected B h β S t - connected B h β S (k * ε)) +
              (connected B h β S (k * ε) - trotterConnected B h β M S k) +
              trotterConnected B h β M S k‖ := congrArg _ hsplit
            _ ≤ _ := norm_add₃_le
    _ ≤ e / 2 + e / 2 + 256 * Cs * G / h * e := add_le_add (add_le_add T1 T2) T3
    _ = (256 * Cs * G / h + 2) * e - e := by ring
    _ ≤ (256 * Cs * G / h + 2) * e := by linarith only [he0]
