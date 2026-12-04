-- Prove2me | solution 1 for QPSpinProfile.corollary_2_7
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:45:05.08634+00:00
-- url     : https://prove2.me/submissions/4bf5abfe-7c88-4709-83f2-fa3d048f5d2d

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_5f.hex_9a.Def_QPSpinProfile_prodStatesOn
import Theorems.hex_6d.hex_08.Thm_QPSpinProfile_lemma_2_6_v2
import Definitions.hex_ae.hex_77.Def_QPSpinProfile_profile
import Definitions.hex_f9.hex_1f.Def_QPSpinProfile_coverNum
import Definitions.hex_f7.hex_73.Def_QPSpinProfile_maxEnergy
import Theorems.hex_7c.hex_e2.Thm_QPSpinProfile_corollary_2_4

section
set_option autoImplicit false

namespace QPSpinProfile.Dev.C27

open Matrix MeasureTheory QPSpinProfile
open scoped ComplexOrder

theorem prod_ne (n : ℕ) : (prodStates n).Nonempty := by
  refine ⟨_, fun _ a => if a = 0 then 1 else 0, fun _ => ?_, rfl⟩
  simp [Fin.sum_univ_two]

theorem prod_dens (n : ℕ) : ∀ σ ∈ prodStates n, WildeQIT.IsDensityOperator σ := by
  rintro σ ⟨ψ, hψ, rfl⟩
  refine ⟨Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
  rw [Matrix.trace_vecMulVec]
  unfold dotProduct
  have h : ∀ x : Fin n → Fin 2, (∏ s, ψ s (x s)) * (star fun x : Fin n → Fin 2 => ∏ s, ψ s (x s)) x
      = ∏ s, ((‖ψ s (x s)‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [Pi.star_apply, star_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [Complex.star_def, Complex.mul_conj']
    push_cast
    rfl
  rw [Finset.sum_congr rfl fun x _ => h x,
    ← Fintype.prod_sum (fun s a => ((‖ψ s a‖ ^ 2 : ℝ) : ℂ))]
  refine Finset.prod_eq_one fun s _ => ?_
  rw [← Complex.ofReal_sum, hψ s, Complex.ofReal_one]

/-- integral of the square root of an entropy bound -/
theorem int_bound (r a b B c M : ℝ) (I : ℝ → ENNReal) (hr : 0 < r) (hM : 0 < M)
    (hMb : a + c + b * (Real.log B - Real.log (2 * r) + 1) ≤ M)
    (hI : ∀ ε, 0 < ε → ε ≤ 2 * r → 0 ≤ a + c + b * (Real.log B - Real.log ε) ∧
      I ε ≤ ENNReal.ofReal (Real.sqrt (a + c + b * (Real.log B - Real.log ε)))) :
    ∫⁻ ε in Set.Ioc 0 (2 * r), I ε ≤ ENNReal.ofReal (2 * r * Real.sqrt M) := by
  set s := Real.sqrt M with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hM
  have h2r : (0:ℝ) ≤ 2 * r := by linarith
  set f : ℝ → ℝ := fun ε => ((a + c + b * (Real.log B - Real.log ε)) / s + s) / 2 with hf
  have hlog : IntervalIntegrable Real.log volume 0 (2 * r) := intervalIntegral.intervalIntegrable_log'
  have h1 : IntervalIntegrable (fun ε => Real.log B - Real.log ε) volume 0 (2 * r) :=
    intervalIntegrable_const.sub hlog
  have h2 : IntervalIntegrable (fun ε => a + c + b * (Real.log B - Real.log ε)) volume 0 (2 * r) :=
    intervalIntegrable_const.add (h1.const_mul b)
  have h3 : IntervalIntegrable f volume 0 (2 * r) :=
    ((h2.div_const s).add intervalIntegrable_const).div_const 2
  have hfi : IntegrableOn f (Set.Ioc 0 (2 * r)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h2r).1 h3
  have hfnn : ∀ ε ∈ Set.Ioc 0 (2 * r), 0 ≤ f ε := by
    intro ε hε
    have := (hI ε hε.1 hε.2).1
    simp only [hf]
    positivity
  have hle : ∀ ε ∈ Set.Ioc 0 (2 * r), I ε ≤ ENNReal.ofReal (f ε) := by
    intro ε hε
    obtain ⟨hy, h⟩ := hI ε hε.1 hε.2
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [hf]
    set y := a + c + b * (Real.log B - Real.log ε)
    have hsq := Real.sq_sqrt hy
    have : Real.sqrt y * (2 * s) ≤ y + s ^ 2 := by nlinarith [sq_nonneg (Real.sqrt y - s)]
    have e : (y / s + s) / 2 = (y + s ^ 2) / (2 * s) := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    exact this
  refine (setLIntegral_mono' measurableSet_Ioc hle).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hfi
    ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall hfnn))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← intervalIntegral.integral_of_le h2r]
  have e : ∫ ε in (0:ℝ)..(2 * r), f ε
      = (2 * r * (a + c + b * (Real.log B - Real.log (2 * r) + 1)) / s + 2 * r * s) / 2 := by
    simp only [hf]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add (h2.div_const s)
      intervalIntegrable_const, intervalIntegral.integral_div,
      intervalIntegral.integral_add intervalIntegrable_const (h1.const_mul b),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const hlog, integral_log]
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, zero_mul, add_zero]
    ring
  rw [e]
  have hMs : M = s ^ 2 := (Real.sq_sqrt hM.le).symm
  have h4 : 2 * r * (a + c + b * (Real.log B - Real.log (2 * r) + 1)) / s ≤ 2 * r * s := by
    rw [div_le_iff₀ hs0]
    have := mul_le_mul_of_nonneg_left hMb h2r
    nlinarith
  linarith

/-- one-step comparison bound -/
theorem core : ∃ C : ℝ, 0 < C ∧
    ∀ (n p m : ℕ) (Cn Bn : Set (Matrix (Qubits n) (Qubits n) ℂ)) (r a b B : ℝ),
      2 ≤ p → p ≤ n → m ≤ n - p → 0 < r → 1 ≤ 2 * r * n →
      Cn.Nonempty → (∀ ρ ∈ Cn, WildeQIT.IsDensityOperator ρ) →
      Bn.Nonempty → (∀ σ ∈ Bn, WildeQIT.IsDensityOperator σ) →
      (∀ ρ ∈ Cn, ∃ J ∈ admissible n m, ∃ σ ∈ convexHull ℝ Bn,
        profileNorm (coordProj J (profile p ρ - profile p σ)) ≤ r) →
      0 ≤ a → 0 ≤ b → 1 ≤ B →
      (∀ ε : ℝ, 0 < ε → ε ≤ 2 * r →
        coverNum ε (profileClass n p Cn) ≠ ⊤ ∧
        Real.log ((coverNum ε (profileClass n p Cn)).toNat : ℝ) ≤ a + b * Real.log (B / ε)) →
      (∫⁻ g, ENNReal.ofReal (deltaRef n p Cn Bn g) ∂(gaussMeasure n p)
        ≤ ENNReal.ofReal (C * (2 * r *
              Real.sqrt (a + b * Real.log (Real.exp 1 * B * n) + ((n:ℝ) + 1) * Real.log 2)
            + Real.sqrt 3 ^ p * Real.sqrt ((p : ℝ) * m)))) ∧
      Integrable (deltaRef n p Cn Bn) (gaussMeasure n p) ∧
      ∀ t : ℝ, 0 < t →
        gaussMeasure n p
            {g | (∫ g', deltaRef n p Cn Bn g' ∂(gaussMeasure n p)) + t ≤ deltaRef n p Cn Bn g}
          ≤ ENNReal.ofReal (Real.exp (-t ^ 2 / (8 * 3 ^ p))) := by
  obtain ⟨C, hC, h26⟩ := lemma_2_6_v2
  refine ⟨C, hC, ?_⟩
  intro n p m Cn Bn r a b B hp hpn hm hr h2rn hCne hCd hBne hBd happ ha hb hB hent
  obtain ⟨hI, hint, htail⟩ := h26 n p m Cn Bn r hp hpn hm hr hCne hCd hBne hBd happ
  refine ⟨?_, hint, htail⟩
  refine hI.trans ?_
  have hn : (0:ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c : ℝ := ((n:ℝ) + 1) * Real.log 2 with hc
  set M := a + b * Real.log (Real.exp 1 * B * n) + c with hM
  have hB0 : 0 < B := by linarith
  have hlogeBn : Real.log (Real.exp 1 * B * n) = 1 + Real.log B + Real.log n := by
    rw [Real.log_mul (mul_ne_zero (Real.exp_ne_zero 1) hB0.ne') hn.ne',
      Real.log_mul (Real.exp_ne_zero 1) hB0.ne', Real.log_exp]
  have hcpos : 0 < c := by positivity
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hMpos : 0 < M := by
    have h1 : 0 ≤ Real.log (Real.exp 1 * B * n) := by
      rw [hlogeBn]
      have := Real.log_nonneg hB
      have := Real.log_nonneg hn1
      linarith
    have := mul_nonneg hb h1
    rw [hM]
    linarith
  have hMb : a + c + b * (Real.log B - Real.log (2 * r) + 1) ≤ M := by
    have h1 : -Real.log (2 * r) ≤ Real.log n := by
      have h2 : 0 ≤ Real.log (2 * r * n) := Real.log_nonneg h2rn
      rw [Real.log_mul (by positivity) hn.ne'] at h2
      linarith
    have h3 : b * (Real.log B - Real.log (2 * r) + 1) ≤ b * Real.log (Real.exp 1 * B * n) := by
      refine mul_le_mul_of_nonneg_left ?_ hb
      rw [hlogeBn]
      linarith
    rw [hM]
    linarith
  have hint2 := int_bound r a b B c M (fun ε =>
    if coverNum ε (profileClass n p Cn) = ⊤ then ⊤ else
      ENNReal.ofReal (Real.sqrt (Real.log
        (2 * ((admissible n m).card : ℝ) * ((coverNum ε (profileClass n p Cn)).toNat : ℝ)))))
    hr hMpos hMb (by
      intro ε hε hε2
      obtain ⟨hfin, hlog⟩ := hent ε hε hε2
      rw [Real.log_div hB0.ne' hε.ne'] at hlog
      set N := (coverNum ε (profileClass n p Cn)).toNat with hN
      have hN0 : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
      refine ⟨by linarith, ?_⟩
      rw [if_neg hfin]
      refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · rw [h0, Nat.cast_zero, mul_zero, Real.log_zero]
        linarith
      have hA : 0 < (admissible n m).card :=
        Finset.card_pos.2 ⟨Finset.univ, by simp [admissible]⟩
      have hA2 : ((admissible n m).card : ℝ) ≤ 2 ^ n := by
        have : (admissible n m).card ≤ 2 ^ n := by
          refine (Finset.card_le_univ _).trans ?_
          rw [Fintype.card_finset, Fintype.card_fin]
        exact_mod_cast this
      have hAr : (0:ℝ) < (admissible n m).card := by exact_mod_cast hA
      have hNr : (0:ℝ) < N := by exact_mod_cast h0
      rw [Real.log_mul (by positivity) hNr.ne', Real.log_mul (by norm_num) hAr.ne']
      have h4 := Real.log_le_log hAr hA2
      rw [Real.log_pow] at h4
      have h5 : c = (n:ℝ) * Real.log 2 + Real.log 2 := by rw [hc]; ring
      linarith)
  refine (add_le_add (mul_le_mul_right hint2 (ENNReal.ofReal C)) le_rfl).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end QPSpinProfile.Dev.C27
end

section
set_option autoImplicit false

namespace QPSpinProfile

open MeasureTheory Filter Topology

theorem chk_corollary_2_7 : ∃ C : ℝ, 0 < C ∧
    ∀ (p : ℕ) (Cl : (n : ℕ) → Set (Matrix (Qubits n) (Qubits n) ℂ)) (a b B : ℕ → ℝ) (A : ℝ),
      2 ≤ p → (∀ n, (Cl n).Nonempty) → (∀ n, ∀ ρ ∈ Cl n, WildeQIT.IsDensityOperator ρ) →
      (∀ n, 0 ≤ a n) → (∀ n, 0 ≤ b n) → (∀ n, 1 ≤ B n) →
      (∀ n : ℕ, p ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        coverNum ε (profileClass n p (Cl n)) ≠ ⊤ ∧
        Real.log ((coverNum ε (profileClass n p (Cl n))).toNat : ℝ) ≤ a n + b n * Real.log (B n / ε)) →
      0 < A →
      (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
        (a n + b n * Real.log (Real.exp 1 * B n * n)) / (n : ℝ) ^ 2 ≤ A + δ) →
      ∀ α : ℝ, 0 < α → α < 1 / 2 →
        (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
          ∫⁻ g, ENNReal.ofReal (deltaRef n p (Cl n) (prodStates n) g / Real.sqrt n) ∂(gaussMeasure n p)
            ≤ ENNReal.ofReal (C * (Real.sqrt 2 ^ p * (p : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt A / Real.sqrt α
                + Real.sqrt 3 ^ p * Real.sqrt ((p : ℝ) * α)) + δ)) ∧
        (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => gaussMeasure n p
          {g | maxEnergy n p (Cl n) g ≤ maxEnergy n p (prodStates n) g +
            (C * (Real.sqrt 2 ^ p * (p : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt A / Real.sqrt α
                + Real.sqrt 3 ^ p * Real.sqrt ((p : ℝ) * α)) + ε) * Real.sqrt n}) atTop (𝓝 1)) := by
  obtain ⟨C0, hC0, h24⟩ := corollary_2_4
  obtain ⟨C1, hC1, hcore⟩ := Dev.C27.core
  refine ⟨max (2 * C1 * C0) C1, lt_max_of_lt_right hC1, ?_⟩
  intro p Cl a b B A hp hne hd ha hb hB hent hA hlim α hα hα2
  set C := max (2 * C1 * C0) C1 with hC
  set P := Real.sqrt 2 ^ p * (p : ℝ) ^ ((3 : ℝ) / 2) with hP
  set R := Real.sqrt 3 ^ p with hR
  set K := C * (P * Real.sqrt A / Real.sqrt α + R * Real.sqrt ((p : ℝ) * α)) with hK
  have hp0 : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hPpos : 0 < P := mul_pos (pow_pos (by positivity) _) (Real.rpow_pos_of_pos hp0 _)
  have hRpos : 0 < R := pow_pos (by positivity) _
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.2 hA
  have hsα : 0 < Real.sqrt α := Real.sqrt_pos.2 hα
  have hK0 : 0 ≤ K := by
    have : 0 < C := lt_max_of_lt_right hC1
    positivity
  set m : ℕ → ℕ := fun n => ⌊α * n⌋₊ with hm
  set r : ℕ → ℝ := fun n => C0 * P / Real.sqrt ((m n : ℝ) + 1) with hr
  have hrpos : ∀ n, 0 < r n := fun n => by
    simp only [hr]
    have : (0:ℝ) < (m n : ℝ) + 1 := by positivity
    have := Real.sqrt_pos.2 this
    positivity
  have hmle : ∀ n : ℕ, (m n : ℝ) ≤ α * n := fun n => Nat.floor_le (by positivity)
  have hmgt : ∀ n : ℕ, α * n < (m n : ℝ) + 1 := fun n => Nat.lt_floor_add_one _
  -- eventual conditions
  have hev : ∀ᶠ n : ℕ in atTop, p ≤ n ∧ m n ≤ n - p ∧ 2 * r n ≤ 1 ∧ 1 ≤ 2 * r n * n ∧ 1 ≤ n := by
    have hnat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop (2 * p), eventually_ge_atTop 1,
      hnat.eventually_ge_atTop ((2 * C0 * P) ^ 2 / α),
      hnat.eventually_ge_atTop (2 / (2 * C0 * P) ^ 2)] with n h1 h2 h3 h4
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast h2
    have hmp : m n ≤ n - p := by
      have h5 : (m n : ℝ) ≤ ((n - p : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]
        have h6 : (2 * (p:ℝ)) ≤ n := by exact_mod_cast h1
        have h7 : α * n ≤ 1 / 2 * n := mul_le_mul_of_nonneg_right hα2.le (by positivity)
        linarith [hmle n]
      exact_mod_cast h5
    have hsm : 0 < Real.sqrt ((m n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    refine ⟨by omega, hmp, ?_, ?_, h2⟩
    · have h5 : 2 * C0 * P ≤ Real.sqrt ((m n : ℝ) + 1) := by
        apply Real.le_sqrt_of_sq_le
        rw [div_le_iff₀ hα] at h3
        nlinarith [hmgt n]
      have e : 2 * r n = 2 * C0 * P / Real.sqrt ((m n : ℝ) + 1) := by
        simp only [hr]; ring
      rw [e, div_le_one hsm]
      exact h5
    · have h5 : Real.sqrt ((m n : ℝ) + 1) ≤ 2 * C0 * P * n := by
        rw [Real.sqrt_le_left (by positivity)]
        have h6 : (m n : ℝ) + 1 ≤ 2 * n := by
          have h7 : α * n ≤ 1 * n := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          linarith [hmle n]
        have h8 : 2 ≤ (2 * C0 * P) ^ 2 * n := by
          rw [div_le_iff₀ (by positivity)] at h4
          linarith
        have h9 := mul_le_mul_of_nonneg_right h8 (show (0:ℝ) ≤ n by positivity)
        nlinarith
      have e : 2 * r n * n = 2 * C0 * P * n / Real.sqrt ((m n : ℝ) + 1) := by
        simp only [hr]; ring
      rw [e, le_div_iff₀ hsm, one_mul]
      exact h5
  have happ : ∀ n, p ≤ n → m n ≤ n - p → ∀ ρ ∈ Cl n, ∃ J ∈ admissible n (m n),
      ∃ σ ∈ convexHull ℝ (prodStates n),
        profileNorm (coordProj J (profile p ρ - profile p σ)) ≤ r n := by
    intro n hpn hmn ρ hρ
    obtain ⟨J, hJ, σ, hσ, hle⟩ := h24 n p (m n) ρ (hd n ρ hρ) hp hpn hmn
    refine ⟨J, by simp [admissible, hJ], σ, hσ, hle.trans (le_of_eq ?_)⟩
    simp only [hr, hP]
    ring
  have hstep : ∀ᶠ n : ℕ in atTop,
      (∫⁻ g, ENNReal.ofReal (deltaRef n p (Cl n) (prodStates n) g) ∂(gaussMeasure n p)
        ≤ ENNReal.ofReal (C1 * (2 * r n *
              Real.sqrt (a n + b n * Real.log (Real.exp 1 * B n * n) + ((n:ℝ) + 1) * Real.log 2)
            + R * Real.sqrt ((p : ℝ) * m n)))) ∧
      Integrable (deltaRef n p (Cl n) (prodStates n)) (gaussMeasure n p) ∧
      ∀ t : ℝ, 0 < t → gaussMeasure n p
          {g | (∫ g', deltaRef n p (Cl n) (prodStates n) g' ∂(gaussMeasure n p)) + t
              ≤ deltaRef n p (Cl n) (prodStates n) g}
        ≤ ENNReal.ofReal (Real.exp (-t ^ 2 / (8 * 3 ^ p))) := by
    filter_upwards [hev] with n ⟨hpn, hmn, h2r, h2rn, _⟩
    exact hcore n p (m n) (Cl n) (prodStates n) (r n) (a n) (b n) (B n) hp hpn hmn (hrpos n) h2rn
      (hne n) (hd n) (Dev.C27.prod_ne n) (Dev.C27.prod_dens n) (happ n hpn hmn) (ha n) (hb n) (hB n)
      (fun ε hε h => hent n hpn ε hε (h.trans h2r))
  have first : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      ∫⁻ g, ENNReal.ofReal (deltaRef n p (Cl n) (prodStates n) g / Real.sqrt n) ∂(gaussMeasure n p)
        ≤ ENNReal.ofReal (K + δ) := by
    intro δ hδ
    set E := 2 * C1 * C0 * P / Real.sqrt α with hE
    have hEpos : 0 < E := by positivity
    set δ' := δ * Real.sqrt A / E with hδ'
    have hδ'pos : 0 < δ' := by positivity
    have hlog2 : ∀ᶠ n : ℕ in atTop, ((n:ℝ) + 1) * Real.log 2 / (n:ℝ) ^ 2 ≤ δ' := by
      have hnat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      filter_upwards [hnat.eventually_ge_atTop (2 * Real.log 2 / δ'), eventually_ge_atTop 1]
        with n h1 h2
      have hn1 : (1:ℝ) ≤ n := by exact_mod_cast h2
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hδ'pos] at h1
      have h3 := mul_le_mul_of_nonneg_right h1 (show (0:ℝ) ≤ n by positivity)
      have h4 := mul_le_mul_of_nonneg_right hn1 hl2.le
      nlinarith
    filter_upwards [hstep, hev, hlim δ' hδ'pos, hlog2] with n hs ⟨_, _, _, _, hn⟩ hG hl
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
    have e : ∀ g, ENNReal.ofReal (deltaRef n p (Cl n) (prodStates n) g / Real.sqrt n)
        = ENNReal.ofReal (deltaRef n p (Cl n) (prodStates n) g) * ENNReal.ofReal (Real.sqrt n)⁻¹ := by
      intro g
      rw [div_eq_mul_inv, ENNReal.ofReal_mul' (by positivity)]
    simp only [e]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_left hs.1 _).trans ?_
    rw [← ENNReal.ofReal_mul' (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    set M := a n + b n * Real.log (Real.exp 1 * B n * n) + ((n:ℝ) + 1) * Real.log 2 with hM
    have hMn : Real.sqrt M / n ≤ Real.sqrt A + δ' / Real.sqrt A := by
      have h1 : M / (n:ℝ) ^ 2 ≤ A + 2 * δ' := by
        rw [hM, add_div]
        linarith
      have h2 : M ≤ ((Real.sqrt A + δ' / Real.sqrt A) * n) ^ 2 := by
        rw [div_le_iff₀ (by positivity)] at h1
        rw [mul_pow]
        refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
        have h3 : Real.sqrt A * (δ' / Real.sqrt A) = δ' := by field_simp
        rw [add_sq, Real.sq_sqrt hA.le, mul_assoc, h3]
        nlinarith [sq_nonneg (δ' / Real.sqrt A)]
      rw [div_le_iff₀ hn0, Real.sqrt_le_left (by positivity)]
      exact h2
    have hrn : r n ≤ C0 * P / (Real.sqrt α * Real.sqrt n) := by
      simp only [hr]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      rw [← Real.sqrt_mul hα.le]
      exact Real.sqrt_le_sqrt (hmgt n).le
    have hT2 : Real.sqrt ((p:ℝ) * m n) ≤ Real.sqrt ((p:ℝ) * α) * Real.sqrt n := by
      rw [← Real.sqrt_mul (by positivity), mul_assoc]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hmle n) hp0.le)
    have hT1 : 2 * r n * Real.sqrt M * (Real.sqrt n)⁻¹ ≤ 2 * C0 * P / Real.sqrt α * (Real.sqrt M / n) := by
      have h1 : 2 * r n * Real.sqrt M * (Real.sqrt n)⁻¹
          ≤ 2 * (C0 * P / (Real.sqrt α * Real.sqrt n)) * Real.sqrt M * (Real.sqrt n)⁻¹ := by
        gcongr
      refine h1.trans (le_of_eq ?_)
      have h2 : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
      have h3 : 2 * (C0 * P / (Real.sqrt α * Real.sqrt n)) * Real.sqrt M * (Real.sqrt n)⁻¹
          = 2 * C0 * P / Real.sqrt α * (Real.sqrt M / (Real.sqrt n * Real.sqrt n)) := by
        field_simp
      rw [h3, h2]
    have hT2' : R * Real.sqrt ((p:ℝ) * m n) * (Real.sqrt n)⁻¹ ≤ R * Real.sqrt ((p:ℝ) * α) := by
      rw [← div_eq_mul_inv, div_le_iff₀ hsn, mul_assoc]
      exact mul_le_mul_of_nonneg_left hT2 hRpos.le
    have h5 : C1 * (2 * r n * Real.sqrt M + R * Real.sqrt ((p:ℝ) * m n)) * (Real.sqrt n)⁻¹
        ≤ C1 * (2 * C0 * P / Real.sqrt α * (Real.sqrt A + δ' / Real.sqrt A)
            + R * Real.sqrt ((p:ℝ) * α)) := by
      rw [mul_assoc, add_mul]
      refine mul_le_mul_of_nonneg_left (add_le_add (hT1.trans ?_) hT2') hC1.le
      exact mul_le_mul_of_nonneg_left hMn (by positivity)
    refine h5.trans ?_
    have h6 : C1 * (2 * C0 * P / Real.sqrt α * (Real.sqrt A + δ' / Real.sqrt A)
            + R * Real.sqrt ((p:ℝ) * α))
        = (2 * C1 * C0) * (P * Real.sqrt A / Real.sqrt α) + C1 * (R * Real.sqrt ((p:ℝ) * α))
          + E * (δ' / Real.sqrt A) := by
      rw [hE]; ring
    have h7 : E * (δ' / Real.sqrt A) = δ := by
      rw [hδ']; field_simp
    rw [h6, h7, hK, mul_add]
    refine add_le_add (add_le_add ?_ ?_) le_rfl
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  refine ⟨first, ?_⟩
  intro ε hε
  have hprob : ∀ n, IsProbabilityMeasure (gaussMeasure n p) := fun n => by
    unfold gaussMeasure; infer_instance
  have hlow : Tendsto (fun n : ℕ => 1 - ENNReal.ofReal
      (Real.exp (-(ε ^ 2 / (32 * 3 ^ p)) * n))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => Real.exp (-(ε ^ 2 / (32 * 3 ^ p)) * n)) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      exact Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos (by positivity)) tendsto_natCast_atTop_atTop
    have h2 := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1:ENNReal)) (f := atTop))
      (ENNReal.tendsto_ofReal h1) (Or.inl ENNReal.one_ne_top)
    simpa using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (Eventually.of_forall fun n => by
      have := hprob n
      exact prob_le_one)
  filter_upwards [hstep, hev, first (ε / 2) (by positivity)] with n hs ⟨_, _, _, _, hn⟩ hf
  have := hprob n
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  set D := deltaRef n p (Cl n) (prodStates n) with hD
  have hDnn : ∀ g, 0 ≤ D g := fun g => le_max_right _ _
  have hmean : ∫ g, D g ∂(gaussMeasure n p) ≤ (K + ε / 2) * Real.sqrt n := by
    have h1 : ∫ g, D g / Real.sqrt n ∂(gaussMeasure n p) ≤ K + ε / 2 := by
      rw [integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun g => div_nonneg (hDnn g) hsn.le)
        (hs.2.1.div_const _).aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hf
    rw [integral_div, div_le_iff₀ hsn] at h1
    exact h1
  set t := ε / 2 * Real.sqrt n with ht
  have htail := hs.2.2 t (by positivity)
  have hexp : -t ^ 2 / (8 * 3 ^ p) = -(ε ^ 2 / (32 * 3 ^ p)) * n := by
    rw [ht, mul_pow, Real.sq_sqrt hn0.le]
    ring
  rw [hexp] at htail
  set S := {g | maxEnergy n p (Cl n) g ≤ maxEnergy n p (prodStates n) g +
            (K + ε) * Real.sqrt n} with hS
  have hSc : gaussMeasure n p Sᶜ ≤ ENNReal.ofReal (Real.exp (-(ε ^ 2 / (32 * 3 ^ p)) * n)) := by
    refine (measure_mono ?_).trans htail
    intro g hg
    simp only [hS, Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hg
    simp only [Set.mem_setOf_eq]
    have h1 : maxEnergy n p (Cl n) g - maxEnergy n p (prodStates n) g ≤ D g := le_max_left _ _
    have h2 : (K + ε) * Real.sqrt n = (K + ε / 2) * Real.sqrt n + t := by rw [ht]; ring
    linarith
  rw [tsub_le_iff_right]
  have h1 : (1:ENNReal) ≤ gaussMeasure n p S + gaussMeasure n p Sᶜ := by
    rw [← measure_univ (μ := gaussMeasure n p), ← Set.union_compl_self S]
    exact measure_union_le _ _
  exact h1.trans (add_le_add le_rfl hSc)

end QPSpinProfile
end

theorem solution : type_of% @QPSpinProfile.chk_corollary_2_7 := @QPSpinProfile.chk_corollary_2_7
