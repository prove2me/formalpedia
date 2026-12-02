-- Prove2me | solution 1 for GMCPBandit.Regret.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T16:09:50.77869+00:00
-- url     : https://prove2.me/submissions/8192d7f4-84f8-4032-bf49-5be291583e9e

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm
import Theorems.hex_60.hex_bc.Thm_GMCPBandit_Regret_whole_estimate_mse
import Theorems.hex_4a.hex_54.Thm_GMCPBandit_Regret_regret_round_expectation
import Theorems.hex_14.hex_e2.Thm_GMCPBandit_Regret_random_accuracy_next
import Theorems.hex_5b.hex_2d.Thm_GMCPBandit_Regret_expected_exploration_count

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret


private lemma fn_inv_sq_sum (t : ℕ) : ∑ s ∈ Finset.Icc 1 t, (1 / ((s : ℝ) ^ 2)) ≤ 2 := by
  have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (t + 1)
  have he : Finset.Icc 1 t = Finset.Ioo 0 (t + 1) := by
    ext s; simp only [Finset.mem_Icc, Finset.mem_Ioo]; omega
  rw [he]
  simpa [one_div] using h

private lemma fn_harmonic (T : ℕ) : ∑ s ∈ Finset.Icc 1 T, (1 / (s : ℝ)) ≤ 1 + Real.log T := by
  have h := harmonic_le_one_add_log T
  simp_rw [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
  simpa [one_div] using h

/-- a sum of probabilities that are `≤ 1` before `L` and `≤ 2K/t²` afterwards -/
private lemma fn_sum_bound (T : ℕ) (q : ℕ → ℝ) (L Kr : ℝ) (hL : 0 ≤ L) (hK : 0 ≤ Kr)
    (hq1 : ∀ t ∈ Finset.Icc 1 T, q t ≤ 1)
    (hq2 : ∀ t ∈ Finset.Icc 1 T, L ≤ (t : ℝ) → q t ≤ 2 * Kr * (1 / ((t : ℝ) ^ 2))) :
    ∑ t ∈ Finset.Icc 1 T, q t ≤ L + 4 * Kr := by
  classical
  have hsplit : ∀ t ∈ Finset.Icc 1 T,
      q t ≤ 2 * Kr * (1 / ((t : ℝ) ^ 2)) + (if (t : ℝ) < L then 1 else 0) := by
    intro t ht
    have hnn : 0 ≤ 2 * Kr * (1 / ((t : ℝ) ^ 2)) := by positivity
    by_cases h1 : (t : ℝ) < L
    · rw [if_pos h1]; linarith [hq1 t ht]
    · rw [if_neg h1]; linarith [hq2 t ht (not_lt.mp h1)]
  refine (Finset.sum_le_sum hsplit).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 := fn_inv_sq_sum T
  have h2 : ∑ t ∈ Finset.Icc 1 T, (if (t : ℝ) < L then (1 : ℝ) else 0) ≤ L := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsub : (Finset.Icc 1 T).filter (fun t : ℕ => (t : ℝ) < L) ⊆
        (Finset.Icc 1 ⌊L⌋₊ : Finset ℕ) := by
      intro t ht
      rw [Finset.mem_filter] at ht
      rw [Finset.mem_Icc]
      exact ⟨(Finset.mem_Icc.mp ht.1).1, Nat.le_floor ht.2.le⟩
    have := Finset.card_le_card hsub
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at this
    calc (((Finset.Icc 1 T).filter (fun t : ℕ => (t : ℝ) < L)).card : ℝ) ≤ (⌊L⌋₊ : ℝ) := by
          exact_mod_cast this
      _ ≤ L := Nat.floor_le hL
  nlinarith

private lemma fn_log_ge (T : ℕ) (hT : 1 ≤ T) : 1 ≤ 2 * Real.log ((T : ℝ) + 1) := by
  have h2 : Real.log 2 ≤ Real.log ((T : ℝ) + 1) :=
    Real.log_le_log (by norm_num) (by have : (1 : ℝ) ≤ T := by exact_mod_cast hT
                                      linarith)
  have := Real.log_two_gt_d9
  linarith

end GMCPBandit.Regret

open GMCPBandit.Regret

universe u

set_option maxHeartbeats 1000000 in
theorem solution {d K : ℕ} [NeZero K] (hd : 1 ≤ d) (hK : 2 ≤ K)
    (𝒳 : Set (Fin d → ℝ)) (PX : Measure (Fin d → ℝ)) (ν : Measure ℝ) (g : ℝ → ℝ → ℝ)
    (β : Fin K → Fin d → ℝ) (xmax s Rmax βmin b C h pstar κ σ σ2 σ3 : ℝ)
    (Ko Ks : Finset (Fin K))
    (hglm : IsGLMFamily ν g Rmax)
    (hA1 : A1 𝒳 β xmax s Rmax βmin b)
    (hA2 : A2 PX ν g β Rmax C)
    (hA3 : A3 𝒳 PX ν g β Ko Ks h pstar)
    (hA4 : A4 𝒳 PX ν g β Ko h s b κ)
    (hA5 : A5 g Rmax b xmax σ σ2 σ3) :
    ∀ a : ℝ, 2304 * s / (κ * pstar) ≤ a →
    ∃ C0 C4 C5 T0 Cβ : ℝ, 10 ≤ C0 ∧ 0 < C4 ∧ 0 < C5 ∧ 0 < T0 ∧ 0 < Cβ ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K),
      IsPrimitives P 𝒳 PX ν g β Rmax X R V A →
    ∀ sel : WLSelector d, IsWLSelector g Rmax b sel →
    ∀ tb : ArgmaxRule K, IsArgmaxRule tb →
    ∀ T : ℕ, T0 ≤ (T : ℝ) →
      regret P ν g β sel tb ⟨2 * C0 * K, h, C5, C4, a⟩ X R V A T ≤
        Rmax * (T0 + K) +
          (6 * Rmax * K * C0 + 41 * Rmax * K +
            2 * Real.exp (4 * σ2 * xmax * b) * C * Rmax ^ 3 * K * xmax ^ 2 * Cβ * s ^ 3) *
            Real.log ((T : ℝ) + 1) := by
  intro a ha
  obtain ⟨hxmax, hs, hRmax, -, hb, hdom, -, -, hl1⟩ := id hA1
  have hκ : 0 < κ := hA4.1
  have hp : 0 < pstar := hA3.2.1
  have hC : 0 < C := hA2.1
  have hσ2 : 0 < σ2 := hA5.2.1
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  by_cases hgood : IsFiniteMeasure PX ∧ PX 𝒳ᶜ = 0
  swap
  · refine ⟨10, 1, 1, 1, 1, by norm_num, one_pos, one_pos, one_pos, one_pos, ?_⟩
    intro Ω _ P _ X R V A hprim
    exfalso; apply hgood
    have hmap := hprim.law_X 1 le_rfl
    have hXm := hprim.measurable_X 1 le_rfl
    refine ⟨?_, ?_⟩
    · rw [← hmap]; infer_instance
    · rw [← hmap, Measure.map_apply hXm hprim.measurableSet_domain.compl]
      have : X 1 ⁻¹' 𝒳ᶜ = ∅ := by
        ext ω; simp [hprim.mem_domain 1 le_rfl ω]
      rw [this, measure_empty]
  obtain ⟨hfin, hPX⟩ := hgood
  have hF : ∀ r ∈ Set.Icc (-Rmax) Rmax, Differentiable ℝ (fun η => negLogDens g r η) ∧
      ∀ η : ℝ, |η| ≤ b * xmax → |deriv (fun η => negLogDens g r η) η| ≤ σ :=
    fun r hr => ⟨(hA5.2.2.2 r hr).1.differentiable (by simp),
      fun η hη => ((hA5.2.2.2 r hr).2.2 η hη).1⟩
  obtain ⟨C0a, C5a, hC5a, hRA⟩ := random_accuracy_next.{u} hK 𝒳 PX hPX ν g β xmax b Rmax σ hglm
    hxmax.le hb hdom hl1 hF (h / 4) (by have := hA3.1; positivity)
  obtain ⟨C0b, C5b, hC5b, hMSE⟩ := whole_estimate_mse.{u} hd hK 𝒳 PX hPX ν g β xmax s Rmax βmin b h
    pstar κ σ σ2 σ3 Ko Ks hglm hA1 hA3 hA4 hA5
  set C0 := max 20 (max C0a C0b) with hC0
  set C5 := min C5a C5b with hC5
  have hC0a : max 20 C0a ≤ C0 := max_le_max le_rfl (le_max_left _ _)
  have hC0b : max 20 C0b ≤ C0 := max_le_max le_rfl (le_max_right _ _)
  have hC020 : (20 : ℝ) ≤ C0 := le_max_left _ _
  have hC50 : 0 < C5 := lt_min hC5a hC5b
  obtain ⟨C4, CW, hC4, hW⟩ := hMSE C0 hC0b C5 hC50 (min_le_right _ _) a ha
  set t0 : ℝ := 2 * C0 * K with ht0
  have ht00 : 0 < t0 := by positivity
  set L := Rmax * Real.exp (2 * max σ σ2 * xmax * b) * max σ σ2 * xmax with hL
  set CW' := max CW 0 with hCW'
  have hCW'0 : 0 ≤ CW' := le_max_right _ _
  set Q := (K : ℝ) ^ 2 * (4 * C * Rmax * L ^ 2 * CW') with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set Lacc := Real.exp 2 * t0 ^ 2 with hLacc
  set Cst0 := 2 * Rmax * t0 + 2 * Rmax * (Lacc + 4 * K) + Q with hCst0
  set Cst1 := 2 * Rmax * t0 + Q with hCst1
  have hCst0p : 0 ≤ Cst0 := by positivity
  have hCst1p : 0 ≤ Cst1 := by positivity
  set D := 2 * Real.exp (4 * σ2 * xmax * b) * C * Rmax ^ 3 * K * xmax ^ 2 * s ^ 3 with hD
  have hD0 : 0 < D := by positivity
  refine ⟨C0, C4, C5, 1, (2 * Cst0 + Cst1) / D + 1, by linarith, hC4, hC50, one_pos,
    by positivity, ?_⟩
  intro Ω _ P _ X R V A hprim sel hsel tb htb T hT
  have hT1 : 1 ≤ T := by exact_mod_cast hT
  set θ : AlgParams := ⟨2 * C0 * K, h, C5, C4, a⟩ with hθ
  -- per-round bound
  have hround : ∀ t ∈ Finset.Icc 1 T,
      ∫ ω, ((⨆ k, meanFn ν g (X t ω ⬝ᵥ β k)) -
        meanFn ν g (X t ω ⬝ᵥ β (arm ν g sel tb θ X R V A ω t))) ∂P ≤
      2 * Rmax * P.real {ω | explore t0 (fun s => V s ω) t} +
      2 * Rmax * P.real {ω | ∃ j : Fin K, h / 4 <
          |meanFn ν g (X t ω ⬝ᵥ betaRandom sel t0 C5 a X R V A j (t - 1) ω) -
            meanFn ν g (X t ω ⬝ᵥ β j)|} + Q * (1 / (t : ℝ)) := by
    intro t ht
    obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by have := (Finset.mem_Icc.mp ht).1; omega⟩
    have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlam : 0 ≤ lam2 θ.lam20 d n := by
      show 0 ≤ lam2 C4 d n
      unfold lam2; positivity
    have hE : ∀ i ∈ Ko, ∫⁻ ω, ENNReal.ofReal (l1 (betaWhole ν g sel tb θ X R V A i n ω - β i) ^ 2) ∂P ≤
        ENNReal.ofReal (CW' / ((n : ℝ) + 1)) := by
      intro i hi
      refine (hW Ω P X R V A hprim sel hsel tb htb i hi n).trans (ENNReal.ofReal_le_ofReal ?_)
      exact div_le_div_of_nonneg_right (le_max_left _ _) hn0.le
    have hre := regret_round_expectation hK 𝒳 PX ν g β xmax s Rmax βmin b h pstar σ σ2 σ3 C Ko Ks
      hglm hA1 hA2 hA3 hA5 P X R V A hprim sel hsel tb htb θ rfl ha0 n hlam
      (CW' / ((n : ℝ) + 1)) (by positivity) hE
    have e1 : (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 := by push_cast; ring
    have e2 : n + 1 - 1 = n := Nat.add_sub_cancel n 1
    rw [e2, e1]
    have hQe : Q * (1 / ((n : ℝ) + 1)) =
        (K : ℝ) ^ 2 * (4 * C * Rmax * L ^ 2 * (CW' / ((n : ℝ) + 1))) := by rw [hQ]; ring
    rw [hQe]
    exact hre
  -- sums
  have hsumE : ∑ t ∈ Finset.Icc 1 T, P.real {ω | explore t0 (fun s => V s ω) t} ≤
      t0 * (1 + Real.log T) :=
    expected_exploration_count P V A hprim.coins t0 ht00.le T
  have hsumA : ∑ t ∈ Finset.Icc 1 T, P.real {ω | ∃ j : Fin K, h / 4 <
      |meanFn ν g (X t ω ⬝ᵥ betaRandom sel t0 C5 a X R V A j (t - 1) ω) -
        meanFn ν g (X t ω ⬝ᵥ β j)|} ≤ Lacc + 4 * K := by
    refine fn_sum_bound T _ Lacc K (by positivity) (by positivity) (fun t _ => measureReal_le_one)
      (fun t ht hLt => ?_)
    obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by have := (Finset.mem_Icc.mp ht).1; omega⟩
    have e1 : (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 := by push_cast; ring
    rw [e1] at hLt ⊢
    have hlog : 2 * (1 + Real.log (2 * C0 * K)) ≤ Real.log ((n : ℝ) + 1) := by
      have hpos : 0 < Lacc := by positivity
      have h1 : Real.log Lacc ≤ Real.log ((n : ℝ) + 1) := Real.log_le_log hpos hLt
      have h2 : Real.log Lacc = 2 * (1 + Real.log (2 * C0 * K)) := by
        rw [hLacc, Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow, ht0]
        push_cast; ring
      linarith
    have := hRA C0 hC0a C5 hC50 (min_le_left _ _) Ω P X R V A hprim sel hsel a ha0 n hlog
    rw [Nat.add_sub_cancel]
    calc _ ≤ 2 * K / ((n : ℝ) + 1) ^ 2 := this
      _ = 2 * K * (1 / ((n : ℝ) + 1) ^ 2) := by ring
  have hsumQ : ∑ t ∈ Finset.Icc 1 T, Q * (1 / (t : ℝ)) ≤ Q * (1 + Real.log T) := by
    rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (fn_harmonic T) hQ0
  have hlogT : Real.log T ≤ Real.log ((T : ℝ) + 1) :=
    Real.log_le_log (by exact_mod_cast hT1) (by linarith)
  have hlog1 := fn_log_ge T hT1
  have hreg : regret P ν g β sel tb θ X R V A T ≤ (2 * Cst0 + Cst1) * Real.log ((T : ℝ) + 1) := by
    unfold regret
    refine (Finset.sum_le_sum hround).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hR2 : 0 ≤ 2 * Rmax := by positivity
    have e1 := mul_le_mul_of_nonneg_left hsumE hR2
    have e2 := mul_le_mul_of_nonneg_left hsumA hR2
    have hlogT0 : 0 ≤ Real.log T := Real.log_natCast_nonneg T
    calc _ ≤ 2 * Rmax * (t0 * (1 + Real.log T)) + 2 * Rmax * (Lacc + 4 * K) +
          Q * (1 + Real.log T) := by linarith
      _ = Cst0 + Cst1 * Real.log T := by rw [hCst0, hCst1]; ring
      _ ≤ Cst0 * (2 * Real.log ((T : ℝ) + 1)) + Cst1 * Real.log ((T : ℝ) + 1) := by
          have := mul_le_mul_of_nonneg_left hlog1 hCst0p
          have := mul_le_mul_of_nonneg_left hlogT hCst1p
          linarith
      _ = _ := by ring
  refine hreg.trans ?_
  have hlog0 : 0 ≤ Real.log ((T : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hcoef : 2 * Cst0 + Cst1 ≤
      2 * Real.exp (4 * σ2 * xmax * b) * C * Rmax ^ 3 * K * xmax ^ 2 *
        ((2 * Cst0 + Cst1) / D + 1) * s ^ 3 := by
    have e : 2 * Real.exp (4 * σ2 * xmax * b) * C * Rmax ^ 3 * K * xmax ^ 2 *
        ((2 * Cst0 + Cst1) / D + 1) * s ^ 3 = D * ((2 * Cst0 + Cst1) / D + 1) := by
      rw [hD]; ring
    have e2 : D * ((2 * Cst0 + Cst1) / D + 1) = (2 * Cst0 + Cst1) + D := by
      field_simp
    rw [e, e2]
    linarith
  have h1 : 0 ≤ Rmax * (1 + (K : ℝ)) := by positivity
  have h2 : 0 ≤ (6 * Rmax * K * C0 + 41 * Rmax * K) * Real.log ((T : ℝ) + 1) := by positivity
  have h3 := mul_le_mul_of_nonneg_right hcoef hlog0
  nlinarith

