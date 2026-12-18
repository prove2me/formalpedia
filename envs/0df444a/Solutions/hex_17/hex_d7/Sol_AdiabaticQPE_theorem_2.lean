-- Prove2me | solution 1 for AdiabaticQPE.theorem_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:26:54.891622+00:00
-- url     : https://prove2.me/submissions/e3a11933-048b-43dd-8782-73474b52587f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_a3.hex_a8.Def_AdiabaticQPE_Clock
import Definitions.hex_be.hex_e9.Def_AdiabaticQPE_TwoLevel
import Definitions.hex_31.hex_29.Def_AdiabaticQPE_Protocol
import Theorems.hex_54.hex_31.Thm_AdiabaticQPE_theorem_1

open Matrix

namespace T2aux
open AdiabaticQPE

lemma rGap_sq (ν z : ℝ) : rGap ν z ^ 2 = (1 - z) ^ 2 + z ^ 2 * ν ^ 2 := by
  unfold rGap; rw [Real.sq_sqrt (by positivity)]

lemma rcAction_one (ν : ℝ) (hν : 0 < ν) : rcAction ν 1 = Real.pi / (2 * ν) := by
  unfold rcAction
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun z => ν⁻¹ * Real.arctan ((z * (1 + ν ^ 2) - 1) / ν))
        (1 / rGap ν x ^ 2) x := by
    intro x _
    have h1 : HasDerivAt (fun z : ℝ => (z * (1 + ν ^ 2) - 1) / ν) ((1 + ν ^ 2) / ν) x := by
      have := ((hasDerivAt_id x).mul_const (1 + ν ^ 2)).sub_const 1
      simpa using this.div_const ν
    have h2 := ((Real.hasDerivAt_arctan _).comp x h1).const_mul ν⁻¹
    have hpos : 0 < (1 - x) ^ 2 + x ^ 2 * ν ^ 2 := by
      rcases eq_or_ne x 0 with h | h
      · subst h; norm_num
      · have : 0 < x ^ 2 * ν ^ 2 := by positivity
        nlinarith [sq_nonneg (1 - x)]
    have h3 : ν⁻¹ * (1 / (1 + ((x * (1 + ν ^ 2) - 1) / ν) ^ 2) * ((1 + ν ^ 2) / ν)) =
        1 / rGap ν x ^ 2 := by
      rw [rGap_sq]
      have key : ν ^ 2 + (x * (1 + ν ^ 2) - 1) ^ 2 =
          (1 + ν ^ 2) * ((1 - x) ^ 2 + x ^ 2 * ν ^ 2) := by ring
      have hν2 : (0:ℝ) < 1 + ν ^ 2 := by positivity
      rw [div_pow, one_add_div (by positivity), key]
      field_simp
    exact h2.congr_deriv h3
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · have e1 : ((1 : ℝ) * (1 + ν ^ 2) - 1) / ν = ν := by field_simp; ring
    have e0 : ((0 : ℝ) * (1 + ν ^ 2) - 1) / ν = -ν⁻¹ := by field_simp; ring
    rw [e1, e0, Real.arctan_neg, Real.arctan_inv_of_pos hν]
    field_simp
    ring
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const
    · apply Continuous.continuousOn
      unfold rGap; fun_prop
    · intro x _
      rw [rGap_sq]
      rcases eq_or_ne x 0 with h | h
      · subst h; norm_num
      · have : 0 < x ^ 2 * ν ^ 2 := by positivity
        nlinarith [sq_nonneg (1 - x)]

lemma qpeBits_ge_one {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) : 1 ≤ qpeBits ε := by
  unfold qpeBits
  have : 1 ≤ Real.logb 2 (1 / ε) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    rw [le_div_iff₀ hε]; norm_num; linarith
  exact Nat.one_le_iff_ne_zero.mpr (by
    intro h; rw [Nat.ceil_eq_zero] at h; linarith)

lemma qpeBits_lt {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    (qpeBits ε : ℝ) < Real.logb 2 (1 / ε) + 1 := by
  unfold qpeBits
  have h0 : 0 ≤ Real.logb 2 (1 / ε) := by
    apply Real.logb_nonneg (by norm_num); rw [le_div_iff₀ hε]; linarith
  exact Nat.ceil_lt_add_one h0

lemma two_pow_qpeBits_lt {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    (2 : ℝ) ^ qpeBits ε < 2 / ε := by
  have h := qpeBits_lt hε hε2
  have : (2 : ℝ) ^ (qpeBits ε : ℝ) < 2 ^ (Real.logb 2 (1 / ε) + 1) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h
  rw [Real.rpow_natCast, Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num)
    (by positivity), Real.rpow_one] at this
  calc (2 : ℝ) ^ qpeBits ε < 1 / ε * 2 := this
    _ = 2 / ε := by ring

lemma log_inv_ge {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) : Real.log 2 ≤ Real.log (1 / ε) := by
  apply Real.log_le_log (by norm_num); rw [le_div_iff₀ hε]; linarith

lemma qpeBits_le_log {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    (qpeBits ε : ℝ) ≤ 3 * Real.log (1 / ε) := by
  have h := qpeBits_lt hε hε2
  have hl2 : 0.69 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hle := log_inv_ge hε hε2
  rw [Real.logb] at h
  have : Real.log (1 / ε) / Real.log 2 + 1 ≤ 3 * Real.log (1 / ε) := by
    rw [div_add_one (by linarith), div_le_iff₀ (by linarith)]
    nlinarith
  linarith

end T2aux


namespace T2aux
open AdiabaticQPE

lemma Tstage_qpe {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (A : ℝ) (hA : 0 ≤ A) :
    Tstage (qpeNu ε) A ≤ 1.6 * A / ε := by
  have hν : 0 < qpeNu ε := by unfold qpeNu; positivity
  unfold Tstage
  rw [rcAction_one _ hν]
  have h2 := two_pow_qpeBits_lt hε hε2
  have hnu : 1 / qpeNu ε = 2 * 2 ^ qpeBits ε := by
    unfold qpeNu; rw [_root_.one_div_pow, one_div_one_div, pow_succ]; ring
  have hpi : Real.pi < 3.2 := by linarith [Real.pi_lt_d2]
  have e : A / 4 * (Real.pi / (2 * qpeNu ε)) = A * Real.pi / 8 * (1 / qpeNu ε) := by
    field_simp
    ring
  rw [e, hnu]
  have hp : 0 < Real.pi := Real.pi_pos
  calc A * Real.pi / 8 * (2 * 2 ^ qpeBits ε) = A * Real.pi / 4 * 2 ^ qpeBits ε := by ring
    _ ≤ A * Real.pi / 4 * (2 / ε) := by gcongr
    _ ≤ A * 3.2 / 4 * (2 / ε) := by gcongr
    _ = 1.6 * A / ε := by ring

lemma time_bound (q : ℝ) (hq : 1 < q) (C₀ Cq : ℝ) (hC₀ : 1 ≤ C₀) (hCq : 0 < Cq) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε δ : ℝ, 0 < ε → ε ≤ 1 / 2 → 0 < δ → δ < 1 →
      (qpeBits ε : ℝ) * Tstage (qpeNu ε) (qpeA q C₀ Cq ε δ) ≤
        K * (Real.log (1 / ε) / ε) *
          (1 + Real.log (1 / δ) + Real.log (Real.log (Real.exp 1 / ε))) *
          Real.log (Real.exp 1 + Real.log (1 / δ) + Real.log (Real.log (Real.exp 1 / ε))) ^ q := by
  set κ : ℝ := 1 + Real.log C₀ + Real.log 3 with hκ
  have hlogC : 0 ≤ Real.log C₀ := Real.log_nonneg hC₀
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hκ1 : 1 ≤ κ := by linarith
  set κ' : ℝ := 1 + Real.log (2 * κ) with hκ'
  have hκ'1 : 1 ≤ κ' := by
    have : 0 ≤ Real.log (2 * κ) := Real.log_nonneg (by linarith)
    linarith
  refine ⟨5 * Cq * κ * κ' ^ q, by positivity, ?_⟩
  intro ε δ hε hε2 hδ hδ1
  set m := qpeBits ε with hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast qpeBits_ge_one hε hε2
  have hm3 : (m : ℝ) ≤ 3 * Real.log (1 / ε) := qpeBits_le_log hε hε2
  have hl2 := log_inv_ge hε hε2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlε : 0 < Real.log (1 / ε) := by linarith
  have heε : Real.log (Real.exp 1 / ε) = 1 + Real.log (1 / ε) := by
    rw [div_eq_mul_one_div, Real.log_mul (by positivity) (by positivity), Real.log_exp]
  have hll : Real.log (Real.log (1 / ε)) ≤ Real.log (Real.log (Real.exp 1 / ε)) := by
    apply Real.log_le_log hlε; rw [heε]; linarith
  have hll0 : 0 ≤ Real.log (Real.log (Real.exp 1 / ε)) := by
    apply Real.log_nonneg; rw [heε]; linarith
  have hδl : 0 < Real.log (1 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ]; linarith)
  set W := Real.log (1 / δ) + Real.log (Real.log (Real.exp 1 / ε)) with hW
  have hW0 : 0 ≤ W := by linarith
  -- L bounds
  set L := 1 + Real.log (C₀ * (m : ℝ) / Real.sqrt δ) with hL
  have hsq : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hsq1 : Real.sqrt δ ≤ 1 := by rw [Real.sqrt_le_one]; linarith
  have hLexp : Real.log (C₀ * (m : ℝ) / Real.sqrt δ) =
      Real.log C₀ + Real.log m + Real.log (1 / δ) / 2 := by
    rw [Real.log_div (by positivity) hsq.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_sqrt hδ.le, one_div, Real.log_inv]
    ring
  have hL1 : 1 ≤ L := by
    have : 0 ≤ Real.log (C₀ * (m : ℝ) / Real.sqrt δ) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hsq]; nlinarith
    linarith
  have hlogm : Real.log m ≤ Real.log 3 + Real.log (Real.log (Real.exp 1 / ε)) := by
    calc Real.log m ≤ Real.log (3 * Real.log (1 / ε)) := Real.log_le_log (by linarith) hm3
      _ = Real.log 3 + Real.log (Real.log (1 / ε)) := Real.log_mul (by norm_num) hlε.ne'
      _ ≤ _ := by linarith
  have hLW : L ≤ κ * (1 + W) := by
    have : L ≤ κ + W := by rw [hL, hLexp]; linarith
    nlinarith
  have hlogeL : Real.log (Real.exp 1 + L) ≤ κ' * Real.log (Real.exp 1 + W) := by
    have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have hlW1 : 1 ≤ Real.log (Real.exp 1 + W) := by
      rw [Real.le_log_iff_exp_le (by positivity)]; linarith
    have h1 : Real.exp 1 + L ≤ 2 * κ * (Real.exp 1 + W) := by nlinarith
    calc Real.log (Real.exp 1 + L) ≤ Real.log (2 * κ * (Real.exp 1 + W)) :=
          Real.log_le_log (by positivity) h1
      _ = Real.log (2 * κ) + Real.log (Real.exp 1 + W) :=
          Real.log_mul (by positivity) (by positivity)
      _ ≤ Real.log (2 * κ) * Real.log (Real.exp 1 + W) + Real.log (Real.exp 1 + W) := by
          have : 0 ≤ Real.log (2 * κ) := Real.log_nonneg (by linarith)
          nlinarith
      _ = κ' * Real.log (Real.exp 1 + W) := by rw [hκ']; ring
  have hlogeL0 : 0 ≤ Real.log (Real.exp 1 + L) := Real.log_nonneg (by
    have := Real.add_one_le_exp 1; linarith)
  have hA : qpeA q C₀ Cq ε δ = Cq * L * Real.log (Real.exp 1 + L) ^ q := rfl
  have hA0 : 0 ≤ qpeA q C₀ Cq ε δ := by rw [hA]; positivity
  have hAle : qpeA q C₀ Cq ε δ ≤ Cq * (κ * (1 + W)) * (κ' ^ q * Real.log (Real.exp 1 + W) ^ q) := by
    rw [hA]
    have h1 : Real.log (Real.exp 1 + L) ^ q ≤ (κ' * Real.log (Real.exp 1 + W)) ^ q :=
      Real.rpow_le_rpow hlogeL0 hlogeL (by linarith)
    rw [Real.mul_rpow (by linarith) (by
      apply Real.log_nonneg; have := Real.add_one_le_exp 1; linarith)] at h1
    have h2 : 0 ≤ Real.log (Real.exp 1 + L) ^ q := by positivity
    calc Cq * L * Real.log (Real.exp 1 + L) ^ q ≤ Cq * (κ * (1 + W)) * Real.log (Real.exp 1 + L) ^ q := by
          gcongr
      _ ≤ _ := by gcongr
  have hT := Tstage_qpe hε hε2 _ hA0
  have heq : Real.exp 1 + Real.log (1 / δ) + Real.log (Real.log (Real.exp 1 / ε)) =
      Real.exp 1 + W := by rw [hW]; ring
  have heq2 : 1 + Real.log (1 / δ) + Real.log (Real.log (Real.exp 1 / ε)) = 1 + W := by
    rw [hW]; ring
  rw [heq, heq2]
  have hlogW0 : 0 ≤ Real.log (Real.exp 1 + W) ^ q := by
    apply Real.rpow_nonneg; apply Real.log_nonneg; have := Real.add_one_le_exp 1; linarith
  calc (m : ℝ) * Tstage (qpeNu ε) (qpeA q C₀ Cq ε δ)
      ≤ (3 * Real.log (1 / ε)) * (1.6 * qpeA q C₀ Cq ε δ / ε) := by
        apply mul_le_mul hm3 hT (by
          unfold Tstage; rw [rcAction_one _ (by unfold qpeNu; positivity)]
          have : 0 < qpeNu ε := by unfold qpeNu; positivity
          positivity) (by linarith)
    _ = 4.8 * (Real.log (1 / ε) / ε) * qpeA q C₀ Cq ε δ := by ring
    _ ≤ 4.8 * (Real.log (1 / ε) / ε) *
          (Cq * (κ * (1 + W)) * (κ' ^ q * Real.log (Real.exp 1 + W) ^ q)) := by
        gcongr
    _ ≤ 5 * (Real.log (1 / ε) / ε) *
          (Cq * (κ * (1 + W)) * (κ' ^ q * Real.log (Real.exp 1 + W) ^ q)) := by
        gcongr
        norm_num
    _ = 5 * Cq * κ * κ' ^ q * (Real.log (1 / ε) / ε) * (1 + W) *
          Real.log (Real.exp 1 + W) ^ q := by ring

end T2aux

namespace T2aux
open AdiabaticQPE

/-- Norm conservation for `w' = -i H w`, `H` Hermitian, on `[0, T]`. -/
lemma norm_conserved {n : Type} [Fintype n] [DecidableEq n] (H : ℝ → Matrix n n ℂ)
    (w : ℝ → n → ℂ) (T : ℝ) (hT : 0 ≤ T)
    (hH : ∀ t ∈ Set.Icc (0 : ℝ) T, (H t).IsHermitian)
    (hw : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ k,
      HasDerivWithinAt (fun τ => w τ k) (-Complex.I * (H t *ᵥ w t) k) (Set.Icc (0 : ℝ) T) t) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, star (w t) ⬝ᵥ w t = star (w 0) ⬝ᵥ w 0 := by
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt (fun τ => star (w τ) ⬝ᵥ w τ) 0 (Set.Icc (0 : ℝ) T) t := by
    intro t ht
    have h1 : HasDerivWithinAt (fun τ => star (w τ) ⬝ᵥ w τ)
        (∑ k, (star (-Complex.I * (H t *ᵥ w t) k) * w t k +
          star (w t k) * (-Complex.I * (H t *ᵥ w t) k))) (Set.Icc (0 : ℝ) T) t := by
      unfold dotProduct
      apply HasDerivWithinAt.fun_sum
      intro k _
      exact ((hw t ht k).star).mul (hw t ht k)
    convert h1 using 1
    have hh := hH t ht
    have key : star (H t *ᵥ w t) ⬝ᵥ w t = star (w t) ⬝ᵥ (H t *ᵥ w t) := by
      rw [star_mulVec, dotProduct_mulVec, hh.eq]
    have e : (∑ k, (star (-Complex.I * (H t *ᵥ w t) k) * w t k +
          star (w t k) * (-Complex.I * (H t *ᵥ w t) k))) =
        Complex.I * (star (H t *ᵥ w t) ⬝ᵥ w t) - Complex.I * (star (w t) ⬝ᵥ (H t *ᵥ w t)) := by
      unfold dotProduct
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      simp only [star_mul', Pi.star_apply]
      have : star (-Complex.I) = Complex.I := by simp [Complex.conj_I]
      rw [this]
      ring
    rw [e, key, sub_self]
  intro t ht
  have hcont : ContinuousOn (fun τ => star (w τ) ⬝ᵥ w τ) (Set.Icc 0 T) :=
    fun τ hτ => (hd τ hτ).continuousWithinAt
  have := constant_of_has_deriv_right_zero hcont (fun x hx => by
    have h := hd x (Set.Ico_subset_Icc_self hx)
    exact (h.mono (Set.Icc_subset_Icc hx.1 le_rfl)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE hx.2)) t ht
  exact this

end T2aux


namespace T2aux
open AdiabaticQPE BBPSSW.Distill
open scoped Kronecker

/-- `v ⊗ e_b`. -/
def ybl {d m : ℕ} (v : Fin d → ℂ) (b : Fin m → Fin 2) : Fin d × (Fin m → Fin 2) → ℂ :=
  fun p => v p.1 * (if p.2 = b then 1 else 0)

lemma kron_one_mulVec_ybl {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ)
    (b : Fin m → Fin 2) :
    (A ⊗ₖ (1 : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ)) *ᵥ ybl v b = ybl (A *ᵥ v) b := by
  funext p
  simp only [mulVec, dotProduct, ybl, kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single b]
  · simp only [if_true, mul_one, one_apply]; split_ifs <;> ring
  · intro b' _ hb'; simp [hb']
  · simp

lemma one_kron_mulVec_ybl {d m : ℕ} (B : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ)
    (v : Fin d → ℂ) (b : Fin m → Fin 2) (p : Fin d × (Fin m → Fin 2)) :
    (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ B) *ᵥ ybl v b) p = v p.1 * B p.2 b := by
  simp only [mulVec, dotProduct, ybl, kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single p.1]
  · rw [Finset.sum_eq_single b]
    · simp; ring
    · intro b' _ hb'; simp [hb']
    · simp
  · intro x _ hx
    apply Finset.sum_eq_zero; intro b' _
    simp [one_apply, Ne.symm hx]
  · simp

lemma onQubit_update_apply {m : ℕ} (j : Fin m) (σ : Matrix (Fin 2) (Fin 2) ℂ)
    (r : Fin m → Fin 2) (a a' : Fin 2) :
    onQubit j σ (Function.update r j a) (Function.update r j a') = σ a a' := by
  unfold onQubit
  simp only [of_apply, Function.update_self]
  rw [if_pos]
  intro k hk
  simp [Function.update_of_ne hk]

lemma onQubit_apply_ne {m : ℕ} (j : Fin m) (σ : Matrix (Fin 2) (Fin 2) ℂ)
    (r b : Fin m → Fin 2) (hb : ∀ a, b ≠ Function.update r j a) (a' : Fin 2) :
    onQubit j σ b (Function.update r j a') = 0 := by
  unfold onQubit
  simp only [of_apply]
  rw [if_neg]
  intro h
  apply hb (b j)
  funext k
  by_cases hk : k = j
  · subst hk; simp
  · rw [Function.update_of_ne hk, h k hk, Function.update_of_ne hk]

lemma one_kron_onQubit_mulVec {d m : ℕ} (j : Fin m) (σ : Matrix (Fin 2) (Fin 2) ℂ)
    (v : Fin d → ℂ) (r : Fin m → Fin 2) (a' : Fin 2) :
    ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ onQubit j σ) *ᵥ ybl v (Function.update r j a') =
      ∑ a : Fin 2, σ a a' • ybl v (Function.update r j a) := by
  funext p
  rw [one_kron_mulVec_ybl]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ybl]
  by_cases hp : ∃ a, p.2 = Function.update r j a
  · obtain ⟨a, ha⟩ := hp
    rw [ha, onQubit_update_apply]
    rw [Finset.sum_eq_single a]
    · simp; ring
    · intro c _ hc
      have : Function.update r j a ≠ Function.update r j c := by
        intro h; apply hc; have := congrFun h j; simpa using this.symm
      simp [this]
    · simp
  · push_neg at hp
    rw [onQubit_apply_ne j σ r p.2 hp]
    simp [hp]

lemma one_kron_diag_mulVec {d m : ℕ} (f : (Fin m → Fin 2) → ℂ) (v : Fin d → ℂ)
    (b : Fin m → Fin 2) :
    ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Matrix.diagonal f) *ᵥ ybl v b = f b • ybl v b := by
  funext p
  rw [one_kron_mulVec_ybl]
  simp only [Pi.smul_apply, smul_eq_mul, ybl, diagonal_apply]
  by_cases h : p.2 = b
  · subst h; simp; ring
  · simp [h]

lemma midpoint_update {m : ℕ} (j : Fin m) (r : Fin m → Fin 2) (a : Fin 2) :
    AdiabaticQPE.midpoint j (Function.update r j a) = AdiabaticQPE.midpoint j r := by
  unfold AdiabaticQPE.midpoint bitR
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  simp only [Finset.mem_filter] at hl
  rw [Function.update_of_ne (ne_of_lt hl.2)]

/-- The stage Hamiltonian acts on `v ⊗ e_{update r j a'}` (with `H v = λ v`) as the
two-level comparator `h_Δ(s)`, `Δ = λ − μ_j(r)`. -/
lemma stageHam_mulVec {d m : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) (j : Fin m) (s : ℝ)
    (v : Fin d → ℂ) (lam : ℝ) (hv : H *ᵥ v = (lam : ℂ) • v) (r : Fin m → Fin 2) (a' : Fin 2) :
    stageHam H j s *ᵥ ybl v (Function.update r j a') =
      ∑ a : Fin 2, hDelta (lam - AdiabaticQPE.midpoint j r) s a a' •
        ybl v (Function.update r j a) := by
  have hX := one_kron_onQubit_mulVec (d := d) j (pauli .x) v r a'
  have hZ := one_kron_onQubit_mulVec (d := d) j (pauli .z) v r a'
  have hHa : ∀ a, (H ⊗ₖ (1 : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ)) *ᵥ
      ybl v (Function.update r j a) = (lam : ℂ) • ybl v (Function.update r j a) := by
    intro a; rw [kron_one_mulVec_ybl, hv]; funext p; simp only [ybl, mulVec_smul, Pi.smul_apply, smul_eq_mul]; ring
  have hDa : ∀ a, ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ
      Matrix.diagonal (fun b => ((AdiabaticQPE.midpoint j b : ℝ) : ℂ))) *ᵥ
      ybl v (Function.update r j a) =
      ((AdiabaticQPE.midpoint j r : ℝ) : ℂ) • ybl v (Function.update r j a) := by
    intro a; rw [one_kron_diag_mulVec, midpoint_update]
  unfold stageHam
  rw [add_mulVec, smul_mulVec, smul_mulVec, ← mulVec_mulVec, hX, hZ]
  simp only [Fin.sum_univ_two, mulVec_add, mulVec_smul, sub_mulVec, hHa, hDa]
  funext p
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hDelta, Matrix.add_apply,
    Matrix.smul_apply, pauli]
  fin_cases a' <;> simp <;> ring

end T2aux


namespace T2aux
open AdiabaticQPE BBPSSW.Distill
open scoped Kronecker

lemma onQubit_conjTranspose {m : ℕ} (j : Fin m) (σ : Matrix (Fin 2) (Fin 2) ℂ) :
    (onQubit j σ)ᴴ = onQubit j σᴴ := by
  ext b b'
  simp only [conjTranspose_apply, onQubit, of_apply]
  by_cases h : ∀ k, k ≠ j → b' k = b k
  · have h' : ∀ k, k ≠ j → b k = b' k := fun k hk => (h k hk).symm
    rw [if_pos h, if_pos h']
  · have h' : ¬ ∀ k, k ≠ j → b k = b' k := fun h2 => h (fun k hk => (h2 k hk).symm)
    rw [if_neg h, if_neg h', star_zero]

lemma onQubit_z_eq {m : ℕ} (j : Fin m) :
    onQubit j (pauli .z) = Matrix.diagonal (fun b => pauli .z (b j) (b j)) := by
  ext b b'
  simp only [onQubit, of_apply, diagonal_apply]
  by_cases hbb : b = b'
  · subst hbb; simp
  · rw [if_neg hbb]
    by_cases h : ∀ k, k ≠ j → b k = b' k
    · rw [if_pos h]
      have hj : b j ≠ b' j := by
        intro hj; apply hbb; funext k; by_cases hk : k = j
        · subst hk; exact hj
        · exact h k hk
      revert hj; generalize b j = x; generalize b' j = y
      intro hxy; fin_cases x <;> fin_cases y <;> simp [pauli] at hxy ⊢
    · rw [if_neg h]

lemma pauli_x_herm : (pauli .x)ᴴ = pauli .x := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauli]

lemma stageHam_isHermitian {d m : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (j : Fin m) (s : ℝ) : (stageHam H j s).IsHermitian := by
  unfold stageHam
  have e : ((H ⊗ₖ (1 : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) -
        (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ
          Matrix.diagonal (fun b => ((AdiabaticQPE.midpoint j b : ℝ) : ℂ))) *
      ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ onQubit j (pauli .z))) =
      H ⊗ₖ onQubit j (pauli .z) - (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ
        Matrix.diagonal (fun b => ((AdiabaticQPE.midpoint j b : ℝ) : ℂ) * pauli .z (b j) (b j)) := by
    rw [sub_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, onQubit_z_eq, diagonal_mul_diagonal]
    simp
  rw [e]
  have hZ : (onQubit j (pauli .z))ᴴ = onQubit j (pauli .z) := by
    rw [onQubit_conjTranspose]; congr 1; ext a b; fin_cases a <;> fin_cases b <;> simp [pauli]
  have hX : (onQubit j (pauli .x))ᴴ = onQubit j (pauli .x) := by
    rw [onQubit_conjTranspose, pauli_x_herm]
  have hD : (Matrix.diagonal (fun b : Fin m → Fin 2 =>
      ((AdiabaticQPE.midpoint j b : ℝ) : ℂ) * pauli .z (b j) (b j)))ᴴ =
      Matrix.diagonal (fun b : Fin m → Fin 2 =>
        ((AdiabaticQPE.midpoint j b : ℝ) : ℂ) * pauli .z (b j) (b j)) := by
    rw [diagonal_conjTranspose]
    congr 1; funext b
    simp only [Pi.star_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
    congr 1
    generalize b j = x; fin_cases x <;> simp [pauli]
  unfold IsHermitian
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, conjTranspose_sub,
    conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_kronecker, hX, hZ, hD,
    hH.eq, conjTranspose_one]
  congr 1
  · congr 1; simp [Complex.conj_ofReal]
  · congr 1; simp [Complex.conj_ofReal]

lemma ybl_orth {d m : ℕ} (v : Fin d → ℂ) (b b' : Fin m → Fin 2) :
    star (ybl v b) ⬝ᵥ ybl v b' = (star v ⬝ᵥ v) * (if b = b' then 1 else 0) := by
  simp only [dotProduct, ybl, Fintype.sum_prod_type, Pi.star_apply, star_mul']
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single b]
  · by_cases h : b = b' <;> simp [h]
  · intro c _ hc; simp [hc]
  · simp

lemma update_inj {m : ℕ} (j : Fin m) (r : Fin m → Fin 2) (a a' : Fin 2) :
    Function.update r j a = Function.update r j a' ↔ a = a' := by
  constructor
  · intro h; have := congrFun h j; simpa using this
  · intro h; rw [h]

lemma hDelta_star (Δ s : ℝ) (a c : Fin 2) : star (hDelta Δ s c a) = hDelta Δ s a c := by
  fin_cases a <;> fin_cases c <;>
    simp [hDelta, pauli, Matrix.add_apply, Matrix.smul_apply, Complex.conj_ofReal]

end T2aux


namespace T2aux
open AdiabaticQPE BBPSSW.Distill
open scoped Kronecker ComplexOrder

/-- The `2 × 2` block of `U t` on `span{v ⊗ e_{update r j a}}`. -/
noncomputable def blk {d m : ℕ}
    (U : ℝ → Matrix (Fin d × (Fin m → Fin 2)) (Fin d × (Fin m → Fin 2)) ℂ)
    (v : Fin d → ℂ) (j : Fin m) (r : Fin m → Fin 2) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun a a' => star (ybl v (Function.update r j a)) ⬝ᵥ (U t *ᵥ ybl v (Function.update r j a'))

lemma blk_deriv_alg {d m : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian) (j : Fin m)
    (s : ℝ) (W : Matrix (Fin d × (Fin m → Fin 2)) (Fin d × (Fin m → Fin 2)) ℂ)
    (v : Fin d → ℂ) (lam : ℝ) (hv : H *ᵥ v = (lam : ℂ) • v) (r : Fin m → Fin 2) (a a' : Fin 2) :
    (∑ p, star (ybl v (Function.update r j a)) p *
      ∑ q, (-Complex.I * (stageHam H j s * W) p q) * ybl v (Function.update r j a') q) =
    -Complex.I * ∑ c, hDelta (lam - AdiabaticQPE.midpoint j r) s a c *
      (star (ybl v (Function.update r j c)) ⬝ᵥ (W *ᵥ ybl v (Function.update r j a'))) := by
  have e1 : (∑ p, star (ybl v (Function.update r j a)) p *
      ∑ q, (-Complex.I * (stageHam H j s * W) p q) * ybl v (Function.update r j a') q) =
      -Complex.I * (star (ybl v (Function.update r j a)) ⬝ᵥ
        (stageHam H j s *ᵥ (W *ᵥ ybl v (Function.update r j a')))) := by
    rw [mulVec_mulVec]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro p _
    apply Finset.sum_congr rfl; intro q _
    ring
  rw [e1, dotProduct_mulVec]
  have e2 : star (ybl v (Function.update r j a)) ᵥ* stageHam H j s =
      star (stageHam H j s *ᵥ ybl v (Function.update r j a)) := by
    rw [star_mulVec, (stageHam_isHermitian H hH j s).eq]
  rw [e2, stageHam_mulVec H j s v lam hv r a]
  congr 1
  simp only [dotProduct, star_sum, Finset.sum_apply, star_smul, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum, hDelta_star]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro c _; apply Finset.sum_congr rfl; intro p _; ring

lemma blk_isPropagator {d m : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (j : Fin m) (sch : ℝ → ℝ)
    (U : ℝ → Matrix (Fin d × (Fin m → Fin 2)) (Fin d × (Fin m → Fin 2)) ℂ) (T : ℝ)
    (hU : IsPropagator (fun t => stageHam H j (sch t)) U T)
    (v : Fin d → ℂ) (hv1 : star v ⬝ᵥ v = 1) (lam : ℝ) (hv : H *ᵥ v = (lam : ℂ) • v)
    (r : Fin m → Fin 2) :
    IsPropagator (fun t => hDelta (lam - AdiabaticQPE.midpoint j r) (sch t)) (blk U v j r) T := by
  constructor
  · ext a a'
    simp only [blk, hU.1, one_mulVec, ybl_orth, hv1, one_mul, update_inj, one_apply]
  · intro t ht a a'
    have h1 : HasDerivWithinAt (fun τ => blk U v j r τ a a')
        (∑ p, star (ybl v (Function.update r j a)) p *
          ∑ q, (-Complex.I * (stageHam H j (sch t) * U t) p q) *
            ybl v (Function.update r j a') q) (Set.Icc 0 T) t := by
      unfold blk
      simp only [dotProduct, mulVec]
      apply HasDerivWithinAt.fun_sum; intro p _
      apply HasDerivWithinAt.const_mul
      apply HasDerivWithinAt.fun_sum; intro q _
      exact (hU.2 t ht p q).mul_const _
    refine h1.congr_deriv ?_
    rw [blk_deriv_alg H hH j (sch t) (U t) v lam hv r a a']
    simp only [mul_apply, blk]

lemma blk_invariance {d m : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (j : Fin m) (sch : ℝ → ℝ)
    (U : ℝ → Matrix (Fin d × (Fin m → Fin 2)) (Fin d × (Fin m → Fin 2)) ℂ) (T : ℝ) (hT : 0 ≤ T)
    (hU : IsPropagator (fun t => stageHam H j (sch t)) U T)
    (v : Fin d → ℂ) (hv1 : star v ⬝ᵥ v = 1) (lam : ℝ) (hv : H *ᵥ v = (lam : ℂ) • v)
    (r : Fin m → Fin 2) (a' : Fin 2) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, U t *ᵥ ybl v (Function.update r j a') =
      ∑ a, blk U v j r t a a' • ybl v (Function.update r j a) := by
  have hP := blk_isPropagator H hH j sch U T hU v hv1 lam hv r
  set z : ℝ → Fin d × (Fin m → Fin 2) → ℂ := fun t =>
    U t *ᵥ ybl v (Function.update r j a') - ∑ a, blk U v j r t a a' • ybl v (Function.update r j a)
    with hzdef
  have hz : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ k, HasDerivWithinAt (fun τ => z τ k)
      (-Complex.I * (stageHam H j (sch t) *ᵥ z t) k) (Set.Icc (0 : ℝ) T) t := by
    intro t ht k
    have h1 : HasDerivWithinAt (fun τ => (U τ *ᵥ ybl v (Function.update r j a')) k)
        (∑ q, (-Complex.I * (stageHam H j (sch t) * U t) k q) *
          ybl v (Function.update r j a') q) (Set.Icc 0 T) t := by
      simp only [mulVec, dotProduct]
      apply HasDerivWithinAt.fun_sum; intro q _
      exact (hU.2 t ht k q).mul_const _
    have h2 : HasDerivWithinAt (fun τ => (∑ a, blk U v j r τ a a' • ybl v (Function.update r j a)) k)
        (∑ a, (-Complex.I * (hDelta (lam - AdiabaticQPE.midpoint j r) (sch t) * blk U v j r t) a a') *
          ybl v (Function.update r j a) k) (Set.Icc 0 T) t := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      apply HasDerivWithinAt.fun_sum; intro a _
      exact (hP.2 t ht a a').mul_const _
    refine (h1.sub h2).congr_deriv ?_
    have e3 : (∑ q, (-Complex.I * (stageHam H j (sch t) * U t) k q) *
          ybl v (Function.update r j a') q) =
        -Complex.I * (stageHam H j (sch t) *ᵥ (U t *ᵥ ybl v (Function.update r j a'))) k := by
      rw [mulVec_mulVec]; simp only [mulVec, dotProduct, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro q _; ring
    rw [e3]
    simp only [hzdef, mulVec_sub, mulVec_sum, mulVec_smul, Pi.sub_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    simp only [stageHam_mulVec H j (sch t) v lam hv r, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Fin.sum_univ_two, mul_apply]
    ring
  have hcons := norm_conserved (fun t => stageHam H j (sch t)) z T hT
    (fun t _ => stageHam_isHermitian H hH j _) hz
  have h0 : z 0 = 0 := by
    simp only [hzdef, blk, hU.1, one_mulVec, ybl_orth, hv1, one_mul, update_inj]
    funext p
    fin_cases a' <;> simp [Fin.sum_univ_two]
  intro t ht
  have h := hcons t ht
  rw [h0] at h
  simp only [star_zero, dotProduct_zero] at h
  have hz0 : z t = 0 := dotProduct_star_self_eq_zero.mp h
  exact sub_eq_zero.mp hz0

end T2aux


namespace T2aux
open AdiabaticQPE BBPSSW.Distill
open scoped Kronecker ComplexOrder

lemma hDelta_isHermitian (Δ s : ℝ) : (hDelta Δ s).IsHermitian := by
  ext a c; rw [conjTranspose_apply, hDelta_star]

/-- Uniqueness of propagators of a Hermitian generator. -/
lemma propagator_unique {n : Type} [Fintype n] [DecidableEq n] (h : ℝ → Matrix n n ℂ)
    (V V' : ℝ → Matrix n n ℂ) (T : ℝ) (hT : 0 ≤ T)
    (hh : ∀ t ∈ Set.Icc (0 : ℝ) T, (h t).IsHermitian)
    (hV : IsPropagator h V T) (hV' : IsPropagator h V' T) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, V t = V' t := by
  intro t ht
  ext k b
  set w : ℝ → n → ℂ := fun τ k => V τ k b - V' τ k b with hw
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ k, HasDerivWithinAt (fun τ => w τ k)
      (-Complex.I * (h t *ᵥ w t) k) (Set.Icc (0 : ℝ) T) t := by
    intro t ht k
    refine ((hV.2 t ht k b).sub (hV'.2 t ht k b)).congr_deriv ?_
    simp only [hw, mul_apply, mulVec, dotProduct, ← mul_sub, ← Finset.sum_sub_distrib]
  have hc := norm_conserved h w T hT hh hd t ht
  have h0 : w 0 = 0 := by
    funext k; simp [hw, hV.1, hV'.1]
  rw [h0] at hc
  simp only [star_zero, dotProduct_zero] at hc
  have := dotProduct_star_self_eq_zero.mp hc
  have := congrFun this k
  simp only [hw, Pi.zero_apply] at this
  exact sub_eq_zero.mp this

/-- Norm of `V(T)|+⟩` (unnormalized `(1,1)`) is preserved. -/
lemma propagator_plus_norm (h : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (V : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (T : ℝ) (hT : 0 ≤ T) (hh : ∀ t ∈ Set.Icc (0 : ℝ) T, (h t).IsHermitian)
    (hV : IsPropagator h V T) :
    Complex.normSq (V T 0 0 + V T 0 1) + Complex.normSq (V T 1 0 + V T 1 1) = 2 := by
  set w : ℝ → Fin 2 → ℂ := fun τ k => V τ k 0 + V τ k 1 with hw
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ k, HasDerivWithinAt (fun τ => w τ k)
      (-Complex.I * (h t *ᵥ w t) k) (Set.Icc (0 : ℝ) T) t := by
    intro t ht k
    refine ((hV.2 t ht k 0).add (hV.2 t ht k 1)).congr_deriv ?_
    simp only [hw, mul_apply, mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hc := norm_conserved h w T hT hh hd T ⟨hT, le_rfl⟩
  have h0 : w 0 = fun _ => 1 := by
    funext k; fin_cases k <;> simp [hw, hV.1]
  rw [h0] at hc
  have e : star (w T) ⬝ᵥ w T = ((Complex.normSq (w T 0) + Complex.normSq (w T 1) : ℝ) : ℂ) := by
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply]
    push_cast
    rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
    rfl
  rw [e] at hc
  simp only [dotProduct, Fin.sum_univ_two, star_one, mul_one] at hc
  have := congrArg Complex.re hc
  simp only [Complex.ofReal_re] at this
  norm_num at this
  simpa [hw] using this

lemma sum_update_pair {m : ℕ} (k : Fin m) (b'' : Fin m → Fin 2) (g : (Fin m → Fin 2) → ℂ) :
    (∑ b : Fin m → Fin 2, if ∀ l, l ≠ k → b l = b'' l then g b else 0) =
      ∑ c : Fin 2, g (Function.update b'' k c) := by
  rw [← Finset.sum_filter]
  have : (Finset.univ.filter (fun b : Fin m → Fin 2 => ∀ l, l ≠ k → b l = b'' l)) =
      Finset.univ.image (fun c : Fin 2 => Function.update b'' k c) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      refine ⟨b k, ?_⟩
      funext l
      by_cases hl : l = k
      · subst hl; simp
      · rw [Function.update_of_ne hl, h l hl]
    · rintro ⟨c, rfl⟩ l hl
      rw [Function.update_of_ne hl]
  rw [this, Finset.sum_image]
  intro c _ c' _ hcc
  exact (update_inj k b'' c c').mp hcc

end T2aux


namespace T2aux
open AdiabaticQPE BBPSSW.Distill
open scoped Kronecker ComplexOrder

section stages
variable {d m : ℕ}

lemma midpoint_update_gt (j k : Fin m) (hjk : j < k) (b : Fin m → Fin 2) (a : Fin 2) :
    AdiabaticQPE.midpoint j (Function.update b k a) = AdiabaticQPE.midpoint j b := by
  unfold AdiabaticQPE.midpoint bitR
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  simp only [Finset.mem_filter] at hl
  rw [Function.update_of_ne (ne_of_lt (lt_trans hl.2 hjk))]

lemma blk_update_self
    (U : ℝ → Matrix (Fin d × (Fin m → Fin 2)) (Fin d × (Fin m → Fin 2)) ℂ)
    (v : Fin d → ℂ) (j : Fin m) (b : Fin m → Fin 2) (a : Fin 2) (t : ℝ) :
    blk U v j (Function.update b j a) t = blk U v j b t := by
  unfold blk
  funext a a'
  rw [Function.update_idem, Function.update_idem]

/-- The stage-`j` block at the end of the stage. -/
noncomputable def Vc (U : Fin m → ℝ → Matrix (Fin d × (Fin m → Fin 2)) (Fin d × (Fin m → Fin 2)) ℂ)
    (T : ℝ) (v : Fin d → ℂ) (j : Fin m) (b : Fin m → Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  blk (U j) v j b T

/-- `√2 ⟨b_j| V |+⟩`. -/
noncomputable def wfac (U : Fin m → ℝ → Matrix (Fin d × (Fin m → Fin 2)) (Fin d × (Fin m → Fin 2)) ℂ)
    (T : ℝ) (v : Fin d → ℂ) (j : Fin m) (b : Fin m → Fin 2) : ℂ :=
  Vc U T v j b (b j) 0 + Vc U T v j b (b j) 1

noncomputable def amp (U : Fin m → ℝ → Matrix (Fin d × (Fin m → Fin 2)) (Fin d × (Fin m → Fin 2)) ℂ)
    (T : ℝ) (v : Fin d → ℂ) (k : ℕ) (b : Fin m → Fin 2) : ℂ :=
  ∏ j : Fin m, if j.val < k then wfac U T v j b else 1

variable (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian) (sch : ℝ → ℝ)
  (U : Fin m → ℝ → Matrix (Fin d × (Fin m → Fin 2)) (Fin d × (Fin m → Fin 2)) ℂ) (T : ℝ)
  (hT : 0 ≤ T) (hU : ∀ j, IsPropagator (fun t => stageHam H j (sch t)) (U j) T)
  (v : Fin d → ℂ) (hv1 : star v ⬝ᵥ v = 1) (lam : ℝ) (hv : H *ᵥ v = (lam : ℂ) • v)
include hH hT hU hv1 hv

lemma Vc_update_gt (j k : Fin m) (hjk : j < k) (b : Fin m → Fin 2) (a : Fin 2) :
    Vc U T v j (Function.update b k a) = Vc U T v j b := by
  have h1 := blk_isPropagator H hH j sch (U j) T (hU j) v hv1 lam hv (Function.update b k a)
  have h2 := blk_isPropagator H hH j sch (U j) T (hU j) v hv1 lam hv b
  rw [midpoint_update_gt j k hjk] at h1
  exact propagator_unique _ _ _ T hT (fun t _ => hDelta_isHermitian _ _) h1 h2 T ⟨hT, le_rfl⟩

lemma wfac_update_gt (j k : Fin m) (hjk : j < k) (b : Fin m → Fin 2) (a : Fin 2) :
    wfac U T v j (Function.update b k a) = wfac U T v j b := by
  unfold wfac
  rw [Vc_update_gt H hH sch U T hT hU v hv1 lam hv j k hjk,
    Function.update_of_ne (ne_of_lt hjk)]

lemma amp_update (k : ℕ) (hk : k < m) (b : Fin m → Fin 2) (a : Fin 2) :
    amp U T v k (Function.update b ⟨k, hk⟩ a) = amp U T v k b := by
  unfold amp
  apply Finset.prod_congr rfl
  intro j _
  split_ifs with hj
  · exact wfac_update_gt H hH sch U T hT hU v hv1 lam hv j ⟨k, hk⟩ hj b a
  · rfl

omit hH hT hU hv1 hv in
lemma amp_succ (k : ℕ) (hk : k < m) (b : Fin m → Fin 2) :
    amp U T v (k + 1) b = amp U T v k b * wfac U T v ⟨k, hk⟩ b := by
  unfold amp
  have : ∀ j : Fin m, (if j.val < k + 1 then wfac U T v j b else 1) =
      (if j.val < k then wfac U T v j b else 1) *
        (if j = ⟨k, hk⟩ then wfac U T v ⟨k, hk⟩ b else 1) := by
    intro j
    by_cases h1 : j.val < k
    · have h2 : j ≠ ⟨k, hk⟩ := by intro h; rw [h] at h1; simp at h1
      rw [if_pos (by omega), if_pos h1, if_neg h2, mul_one]
    · by_cases h3 : j = ⟨k, hk⟩
      · subst h3; simp
      · have : ¬ j.val < k + 1 := by
          intro h; apply h3; ext; simp; omega
        rw [if_neg this, if_neg h1, if_neg h3, mul_one]
  rw [Finset.prod_congr rfl (fun j _ => this j), Finset.prod_mul_distrib,
    Finset.prod_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]

lemma stage_step (k : ℕ) (hk : k < m) (c : ℂ) :
    U ⟨k, hk⟩ T *ᵥ (∑ b, (c * amp U T v k b) • ybl v b) =
      ∑ b, (c * amp U T v (k + 1) b) • ybl v b := by
  set kk : Fin m := ⟨k, hk⟩ with hkk
  have hinv : ∀ b, U kk T *ᵥ ybl v b =
      ∑ a, blk (U kk) v kk b T a (b kk) • ybl v (Function.update b kk a) := by
    intro b
    have := blk_invariance H hH kk sch (U kk) T hT (hU kk) v hv1 lam hv b (b kk) T ⟨hT, le_rfl⟩
    simpa only [Function.update_eq_self] using this
  rw [mulVec_sum]
  simp_rw [mulVec_smul, hinv]
  funext p
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ybl]
  have helper : ∀ b : Fin m → Fin 2, (∑ a, blk (U kk) v kk b T a (b kk) *
      (v p.1 * if p.2 = Function.update b kk a then 1 else 0)) =
      v p.1 * (if ∀ l, l ≠ kk → b l = p.2 l then blk (U kk) v kk b T (p.2 kk) (b kk) else 0) := by
    intro b
    by_cases h : ∀ l, l ≠ kk → b l = p.2 l
    · have hp : p.2 = Function.update b kk (p.2 kk) := by
        funext l; by_cases hl : l = kk
        · subst hl; simp
        · rw [Function.update_of_ne hl, h l hl]
      rw [if_pos h, Finset.sum_eq_single (p.2 kk)]
      · rw [if_pos hp]; ring
      · intro a _ ha
        rw [if_neg]; · ring
        intro h2; apply ha; rw [hp] at h2
        exact ((update_inj kk b _ _).mp h2).symm
      · simp
    · rw [if_neg h, mul_zero]
      apply Finset.sum_eq_zero
      intro a _
      rw [if_neg]; · ring
      intro h2; apply h; intro l hl; rw [h2, Function.update_of_ne hl]
  simp_rw [helper]
  have e1 : (∑ b, c * amp U T v k b * (v p.1 * if ∀ l, l ≠ kk → b l = p.2 l then
      blk (U kk) v kk b T (p.2 kk) (b kk) else 0)) =
      c * v p.1 * ∑ b, (if ∀ l, l ≠ kk → b l = p.2 l then
        amp U T v k b * blk (U kk) v kk b T (p.2 kk) (b kk) else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    split_ifs <;> ring
  rw [e1, sum_update_pair kk p.2]
  rw [Finset.sum_eq_single p.2]
  · rw [if_pos rfl]
    have hampu : ∀ (b : Fin m → Fin 2) (a : Fin 2),
        amp U T v k (Function.update b kk a) = amp U T v k b :=
      fun b a => amp_update H hH sch U T hT hU v hv1 lam hv k hk b a
    simp only [hampu, blk_update_self, Function.update_self]
    rw [amp_succ U T v k hk, Fin.sum_univ_two]
    unfold wfac Vc
    ring
  · intro b _ hb; rw [if_neg (Ne.symm hb)]; ring
  · simp

end stages
end T2aux


namespace T2aux

section tree
variable {m : ℕ}

/-- Flip bit `k`. -/
def flipb (k : Fin m) (b : Fin m → Fin 2) : Fin m → Fin 2 :=
  Function.update b k (if b k = 0 then 1 else 0)

lemma flipb_flipb (k : Fin m) (b : Fin m → Fin 2) : flipb k (flipb k b) = b := by
  unfold flipb
  rw [Function.update_idem, Function.update_self]
  funext l
  by_cases hl : l = k
  · subst hl; simp only [Function.update_self]
    generalize b l = x; fin_cases x <;> simp
  · rw [Function.update_of_ne hl]

/-- Pairing identity. -/
lemma sum_pair (k : Fin m) (f : (Fin m → Fin 2) → ℝ) :
    ∑ b, f b = (1 / 2) * ∑ b, (f (Function.update b k 0) + f (Function.update b k 1)) := by
  have hflip : ∑ b, f (flipb k b) = ∑ b, f b := by
    let e : (Fin m → Fin 2) ≃ (Fin m → Fin 2) :=
      ⟨flipb k, flipb k, flipb_flipb k, flipb_flipb k⟩
    exact Equiv.sum_comp e f
  have hpt : ∀ b, f (Function.update b k 0) + f (Function.update b k 1) = f b + f (flipb k b) := by
    intro b
    unfold flipb
    have hb : ∀ c, b k = c → Function.update b k c = b := fun c hc => by
      rw [← hc, Function.update_eq_self]
    generalize hx : b k = x
    fin_cases x
    · simp only [Fin.zero_eta, Fin.isValue, if_true]; rw [hb 0 hx]
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, if_false]; rw [hb 1 hx]; ring
  simp_rw [hpt]
  rw [Finset.sum_add_distrib, hflip]
  ring

/-- Union bound over the first resolved wrong branch. -/
lemma tree_bound (p : Fin m → (Fin m → Fin 2) → ℝ) (cons : ℕ → (Fin m → Fin 2) → Prop)
    [∀ k, DecidablePred (cons k)] (β2 : ℝ) (hβ : 0 ≤ β2)
    (hp0 : ∀ j b, 0 ≤ p j b)
    (hpsum : ∀ j b, p j (Function.update b j 0) + p j (Function.update b j 1) = 1)
    (hpinv : ∀ (j k : Fin m) b a, j < k → p j (Function.update b k a) = p j b)
    (hcons0 : ∀ b, cons 0 b)
    (hconsinv : ∀ (k : ℕ) (hk : k < m) b a, (cons k (Function.update b ⟨k, hk⟩ a) ↔ cons k b))
    (hmono : ∀ k, k < m → ∀ b, cons (k + 1) b → cons k b)
    (hwrong : ∀ (k : ℕ) (hk : k < m) b, cons k b → ¬ cons (k + 1) b → p ⟨k, hk⟩ b ≤ β2)
    (hpair : ∀ (k : ℕ) (hk : k < m) b, cons k b →
      cons (k + 1) (Function.update b ⟨k, hk⟩ 0) ∨ cons (k + 1) (Function.update b ⟨k, hk⟩ 1)) :
    ∑ b, (if cons m b then 0 else ∏ j, p j b) ≤ m * β2 := by
  -- q k j b
  let q : ℕ → Fin m → (Fin m → Fin 2) → ℝ := fun k j b => if j.val < k then p j b else 1 / 2
  have hq0 : ∀ k j b, 0 ≤ q k j b := by
    intro k j b; simp only [q]; split_ifs
    · exact hp0 j b
    · norm_num
  have hqinv : ∀ (k : ℕ) (hk : k < m) b a j, q k j (Function.update b ⟨k, hk⟩ a) = q k j b := by
    intro k hk b a j
    simp only [q]
    split_ifs with h
    · exact hpinv j ⟨k, hk⟩ b a h
    · rfl
  have hqsucc : ∀ (k : ℕ) (hk : k < m) b,
      ∏ j, q (k + 1) j b = 2 * p ⟨k, hk⟩ b * ∏ j, q k j b := by
    intro k hk b
    have : ∀ j : Fin m, q (k + 1) j b =
        (if j = ⟨k, hk⟩ then 2 * p ⟨k, hk⟩ b else 1) * q k j b := by
      intro j
      simp only [q]
      by_cases h1 : j.val < k
      · have h2 : j ≠ ⟨k, hk⟩ := by intro h; rw [h] at h1; simp at h1
        rw [if_pos (by omega), if_pos h1, if_neg h2, one_mul]
      · by_cases h3 : j = ⟨k, hk⟩
        · subst h3; simp; ring
        · have : ¬ j.val < k + 1 := by
            intro h; apply h3; ext; simp; omega
          rw [if_neg this, if_neg h1, if_neg h3, one_mul]
    rw [Finset.prod_congr rfl (fun j _ => this j), Finset.prod_mul_distrib,
      Finset.prod_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]
  -- total mass is 1
  have htot : ∀ k, k ≤ m → ∑ b, ∏ j, q k j b = 1 := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [q, Nat.not_lt_zero, if_false, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Finset.sum_const, Fintype.card_pi, Finset.prod_const]
      simp only [Fintype.card_fin, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
        nsmul_eq_mul]
      push_cast
      rw [← mul_pow]; norm_num
    | succ k ih =>
      intro hk
      have hk' : k < m := by omega
      rw [Finset.sum_congr rfl (fun b _ => hqsucc k hk' b)]
      rw [sum_pair ⟨k, hk'⟩]
      have : ∀ b, 2 * p ⟨k, hk'⟩ (Function.update b ⟨k, hk'⟩ 0) *
            ∏ j, q k j (Function.update b ⟨k, hk'⟩ 0) +
          2 * p ⟨k, hk'⟩ (Function.update b ⟨k, hk'⟩ 1) *
            ∏ j, q k j (Function.update b ⟨k, hk'⟩ 1) = 2 * ∏ j, q k j b := by
        intro b
        simp only [hqinv k hk' b]
        rw [← add_mul, ← mul_add, hpsum, mul_one]
      simp_rw [this]
      rw [← Finset.mul_sum, ih (by omega)]
      norm_num
  -- potential
  have hpot : ∀ k, k ≤ m →
      ∑ b, (if cons k b then 0 else ∏ j, q k j b) ≤ k * β2 := by
    intro k
    induction k with
    | zero => intro _; simp [hcons0]
    | succ k ih =>
      intro hk
      have hk' : k < m := by omega
      have ih' := ih (by omega)
      -- split
      have hsplit : ∀ b, (if cons (k + 1) b then 0 else ∏ j, q (k + 1) j b) ≤
          (if cons k b then 0 else 2 * p ⟨k, hk'⟩ b * ∏ j, q k j b) +
          (if cons k b ∧ ¬ cons (k + 1) b then 2 * β2 * ∏ j, q k j b else 0) := by
        intro b
        rw [hqsucc k hk' b]
        have hP := Finset.prod_nonneg (fun j (_ : j ∈ Finset.univ) => hq0 k j b)
        by_cases h1 : cons (k + 1) b
        · rw [if_pos h1, if_pos (hmono k hk' b h1)]
          simp [h1]
        · rw [if_neg h1]
          by_cases h2 : cons k b
          · rw [if_pos h2, if_pos ⟨h2, h1⟩, zero_add]
            have := hwrong k hk' b h2 h1
            have := hp0 ⟨k, hk'⟩ b
            nlinarith
          · rw [if_neg h2]
            simp [h2]
      have hA : ∑ b, (if cons k b then 0 else 2 * p ⟨k, hk'⟩ b * ∏ j, q k j b) =
          ∑ b, (if cons k b then 0 else ∏ j, q k j b) := by
        rw [sum_pair ⟨k, hk'⟩]
        have : ∀ b, ((if cons k (Function.update b ⟨k, hk'⟩ 0) then 0 else
              2 * p ⟨k, hk'⟩ (Function.update b ⟨k, hk'⟩ 0) *
                ∏ j, q k j (Function.update b ⟨k, hk'⟩ 0)) +
            (if cons k (Function.update b ⟨k, hk'⟩ 1) then 0 else
              2 * p ⟨k, hk'⟩ (Function.update b ⟨k, hk'⟩ 1) *
                ∏ j, q k j (Function.update b ⟨k, hk'⟩ 1))) =
            2 * (if cons k b then 0 else ∏ j, q k j b) := by
          intro b
          simp only [hconsinv k hk' b, hqinv k hk' b]
          split_ifs
          · ring
          · rw [← add_mul, ← mul_add, hpsum]; ring
        simp_rw [this]
        rw [← Finset.mul_sum]; ring
      have hB : ∑ b, (if cons k b ∧ ¬ cons (k + 1) b then 2 * β2 * ∏ j, q k j b else 0) ≤ β2 := by
        rw [sum_pair ⟨k, hk'⟩]
        have : ∀ b, ((if cons k (Function.update b ⟨k, hk'⟩ 0) ∧
                ¬ cons (k + 1) (Function.update b ⟨k, hk'⟩ 0) then
              2 * β2 * ∏ j, q k j (Function.update b ⟨k, hk'⟩ 0) else 0) +
            (if cons k (Function.update b ⟨k, hk'⟩ 1) ∧
                ¬ cons (k + 1) (Function.update b ⟨k, hk'⟩ 1) then
              2 * β2 * ∏ j, q k j (Function.update b ⟨k, hk'⟩ 1) else 0)) ≤
            2 * β2 * ∏ j, q k j b := by
          intro b
          simp only [hconsinv k hk' b, hqinv k hk' b]
          have hP := Finset.prod_nonneg (fun j (_ : j ∈ Finset.univ) => hq0 k j b)
          have hX : 0 ≤ 2 * β2 * ∏ j, q k j b := by positivity
          by_cases h2 : cons k b
          · rcases hpair k hk' b h2 with h3 | h3
            · rw [if_neg (by tauto)]; split_ifs <;> linarith
            · rw [if_neg (show ¬ (cons k b ∧ ¬ cons (k + 1) (Function.update b ⟨k, hk'⟩ 1)) by tauto)]
              split_ifs <;> linarith
          · rw [if_neg (by tauto), if_neg (by tauto)]; linarith
        calc (1 / 2) * ∑ b, _ ≤ (1 / 2) * ∑ b, 2 * β2 * ∏ j, q k j b := by
              gcongr with b; exact this b
          _ = β2 * ∑ b, ∏ j, q k j b := by rw [← Finset.mul_sum]; ring
          _ = β2 := by rw [htot k (by omega), mul_one]
      calc ∑ b, (if cons (k + 1) b then 0 else ∏ j, q (k + 1) j b)
          ≤ ∑ b, ((if cons k b then 0 else 2 * p ⟨k, hk'⟩ b * ∏ j, q k j b) +
            (if cons k b ∧ ¬ cons (k + 1) b then 2 * β2 * ∏ j, q k j b else 0)) :=
            Finset.sum_le_sum (fun b _ => hsplit b)
        _ = ∑ b, (if cons k b then 0 else ∏ j, q k j b) +
            ∑ b, (if cons k b ∧ ¬ cons (k + 1) b then 2 * β2 * ∏ j, q k j b else 0) := by
            rw [Finset.sum_add_distrib, hA]
        _ ≤ k * β2 + β2 := add_le_add ih' hB
        _ = ((k + 1 : ℕ) : ℝ) * β2 := by push_cast; ring
  have hfin := hpot m le_rfl
  have : ∀ b, ∏ j, q m j b = ∏ j, p j b := by
    intro b; apply Finset.prod_congr rfl; intro j _; simp [q, j.isLt]
  simpa only [this] using hfin

end tree
end T2aux


namespace T2aux
open AdiabaticQPE BBPSSW.Distill
open scoped Kronecker ComplexOrder

section final
variable {d m : ℕ}

lemma evol_amp (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian) (sch : ℝ → ℝ)
    (U : Fin m → ℝ → Matrix (Fin d × (Fin m → Fin 2)) (Fin d × (Fin m → Fin 2)) ℂ) (T : ℝ)
    (hT : 0 ≤ T) (hU : ∀ j, IsPropagator (fun t => stageHam H j (sch t)) (U j) T)
    (v : Fin d → ℂ) (hv1 : star v ⬝ᵥ v = 1) (lam : ℝ) (hv : H *ᵥ v = (lam : ℂ) • v) (c : ℂ) :
    qpeEvolution U T *ᵥ (∑ b, (c * amp U T v 0 b) • ybl v b) =
      ∑ b, (c * amp U T v m b) • ybl v b := by
  have key : ∀ k (hk : k ≤ m),
      ((List.ofFn (fun j : Fin k => U ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ T)).reverse.prod) *ᵥ
        (∑ b, (c * amp U T v 0 b) • ybl v b) = ∑ b, (c * amp U T v k b) • ybl v b := by
    intro k
    induction k with
    | zero => intro hk; simp
    | succ k ih =>
      intro hk
      rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.prod_cons, ← mulVec_mulVec]
      simp only [Fin.coe_castSucc, Fin.val_last]
      rw [ih (by omega)]
      exact stage_step H hH sch U T hT hU v hv1 lam hv k (by omega) c
  have := key m le_rfl
  unfold qpeEvolution
  simpa only [Fin.eta] using this

lemma kron_mulVec_ybl (A : Matrix (Fin d) (Fin d) ℂ)
    (B : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) (w : Fin d → ℂ) (b : Fin m → Fin 2)
    (p : Fin d × (Fin m → Fin 2)) :
    ((A ⊗ₖ B) *ᵥ ybl w b) p = (A *ᵥ w) p.1 * B p.2 b := by
  simp only [mulVec, dotProduct, ybl, kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single b]
  · simp; ring
  · intro b' _ hb'; simp [hb']
  · simp

lemma eig_orth {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) (i i' : Fin d) :
    star (⇑(hH.eigenvectorBasis i)) ⬝ᵥ ⇑(hH.eigenvectorBasis i') = if i = i' then 1 else 0 := by
  have h := orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal i i'
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
  exact h

lemma failProj_mulVec_ybl {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) (ε : ℝ)
    (i' : Fin d) (b : Fin m → Fin 2) :
    failProj hH m ε *ᵥ ybl (⇑(hH.eigenvectorBasis i')) b =
      (if |centerEst b - hH.eigenvalues i'| ≤ ε then (0 : ℂ) else 1) •
        ybl (⇑(hH.eigenvectorBasis i')) b := by
  unfold failProj
  rw [sub_mulVec, one_mulVec, sum_mulVec]
  funext p
  simp only [Pi.sub_apply, Finset.sum_apply, kron_mulVec_ybl, Pi.smul_apply, smul_eq_mul]
  have hvm : ∀ i, (vecMulVec (⇑(hH.eigenvectorBasis i)) (star ⇑(hH.eigenvectorBasis i)) *ᵥ
      ⇑(hH.eigenvectorBasis i')) p.1 =
      (hH.eigenvectorBasis i) p.1 * (if i = i' then 1 else 0) := by
    intro i
    rw [← eig_orth hH i i']
    simp only [mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _; ring
  simp only [hvm]
  rw [Finset.sum_eq_single i']
  · simp only [if_true, mul_one, validEst, diagonal_apply, ybl]
    by_cases hb : p.2 = b
    · subst hb; split_ifs <;> ring
    · simp [hb]
  · intro i _ hi; simp [hi]
  · simp

lemma vecNorm_sq_sum {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    (β : Fin d → (Fin m → Fin 2) → ℂ) :
    vecNorm (∑ i, ∑ b, β i b • ybl (⇑(hH.eigenvectorBasis i)) b) ^ 2 =
      ∑ i, ∑ b, Complex.normSq (β i b) := by
  unfold vecNorm
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))]
  have hy : ∀ p : Fin d × (Fin m → Fin 2),
      (∑ i, ∑ b, β i b • ybl (⇑(hH.eigenvectorBasis i)) b) p =
        (∑ i, β i p.2 • hH.eigenvectorBasis i) p.1 := by
    intro p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ybl]
    rw [WithLp.ofLp_sum]
    simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_eq_single p.2]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  simp only [hy]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  have h1 := hH.eigenvectorBasis.sum_repr_symm (WithLp.toLp 2 (fun i => β i b))
  have h2 : ‖hH.eigenvectorBasis.repr.symm (WithLp.toLp 2 (fun i => β i b))‖ ^ 2 =
      ∑ i, Complex.normSq (β i b) := by
    rw [LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq]
    simp [Complex.normSq_eq_norm_sq]
  rw [← h1, EuclideanSpace.norm_sq_eq] at h2
  simp only [Complex.normSq_eq_norm_sq] at h2 ⊢
  simpa using h2

end final
end T2aux


namespace T2aux
open AdiabaticQPE BBPSSW.Distill

lemma normSq_entry_le (M : Matrix (Fin 2) (Fin 2) ℂ) (x : Fin 2 → ℂ) (a : Fin 2) :
    Complex.normSq ((M *ᵥ x) a) ≤
      specNorm M ^ 2 * (Complex.normSq (x 0) + Complex.normSq (x 1)) := by
  have h1 := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M).le_opNorm (WithLp.toLp 2 x)
  rw [Matrix.toEuclideanCLM_toLp] at h1
  have hn : ∀ y : Fin 2 → ℂ, ‖(WithLp.toLp 2 y : EuclideanSpace ℂ (Fin 2))‖ ^ 2 =
      Complex.normSq (y 0) + Complex.normSq (y 1) := by
    intro y
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp [Complex.normSq_eq_norm_sq]
  have h2 : ‖(WithLp.toLp 2 (M *ᵥ x) : EuclideanSpace ℂ (Fin 2))‖ ^ 2 ≤
      (specNorm M * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Fin 2))‖) ^ 2 := by
    apply pow_le_pow_left₀ (norm_nonneg _) h1
  rw [mul_pow, hn, hn] at h2
  have h3 : Complex.normSq ((M *ᵥ x) a) ≤
      Complex.normSq ((M *ᵥ x) 0) + Complex.normSq ((M *ᵥ x) 1) := by
    fin_cases a
    · simp only [Fin.zero_eta]; linarith [Complex.normSq_nonneg ((M *ᵥ x) 1)]
    · simp only [Fin.mk_one]; linarith [Complex.normSq_nonneg ((M *ᵥ x) 0)]
  linarith

lemma hDelta_zero (Δ : ℝ) : hDelta Δ 0 = !![0, -1; -1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hDelta, pauli]

lemma hDelta_one (Δ : ℝ) : hDelta Δ 1 = !![(Δ : ℂ), 0; 0, -(Δ : ℂ)] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hDelta, pauli]

lemma groundProj2_hDelta_zero_mulVec (Δ : ℝ) :
    groundProj2 (hDelta Δ 0) *ᵥ ![1, 1] = ![1, 1] := by
  have hg : halfGap2 (hDelta Δ 0) = 1 := by
    rw [hDelta_zero]; simp [halfGap2]
  unfold groundProj2
  rw [hg, hDelta_zero]
  ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> ring

lemma one_sub_groundProj2_hDelta_one_row (Δ : ℝ) (y : Fin 2 → ℂ) (a : Fin 2)
    (h : (0 < Δ ∧ a = 0) ∨ (Δ < 0 ∧ a = 1)) :
    ((1 - groundProj2 (hDelta Δ 1)) *ᵥ y) a = y a := by
  have hg : halfGap2 (hDelta Δ 1) = |Δ| := by
    rw [hDelta_one]
    simp only [halfGap2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [show ((Δ : ℂ) - -(Δ : ℂ)) / 2 = (Δ : ℂ) by ring, Complex.normSq_ofReal, map_zero,
      add_zero, ← sq, Real.sqrt_sq_eq_abs]
  unfold groundProj2
  rw [hg, hDelta_one]
  rcases h with ⟨hΔ, rfl⟩ | ⟨hΔ, rfl⟩
  · rw [abs_of_pos hΔ]
    have : (Δ : ℂ) ≠ 0 := by exact_mod_cast hΔ.ne'
    simp [mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply, this]
  · rw [abs_of_neg hΔ]
    have : (Δ : ℂ) ≠ 0 := by exact_mod_cast hΔ.ne
    simp [mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply, this]

/-- The wrong-branch amplitude is bounded by the leakage norm. -/
lemma wrong_amp_le (Δ : ℝ) (V : Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 2)
    (h : (0 < Δ ∧ a = 0) ∨ (Δ < 0 ∧ a = 1)) :
    Complex.normSq (V a 0 + V a 1) ≤
      2 * specNorm ((1 - groundProj2 (hDelta Δ 1)) * V * groundProj2 (hDelta Δ 0)) ^ 2 := by
  have h1 := normSq_entry_le ((1 - groundProj2 (hDelta Δ 1)) * V * groundProj2 (hDelta Δ 0))
    ![1, 1] a
  rw [← mulVec_mulVec, groundProj2_hDelta_zero_mulVec, ← mulVec_mulVec,
    one_sub_groundProj2_hDelta_one_row Δ _ a h] at h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.normSq_one] at h1
  have e : (V *ᵥ ![1, 1]) a = V a 0 + V a 1 := by
    simp [mulVec, dotProduct, Fin.sum_univ_two]
  rw [e] at h1
  linarith

end T2aux


namespace T2aux
open AdiabaticQPE

section cons
variable {m : ℕ}

noncomputable def valk (k : ℕ) (b : Fin m → Fin 2) : ℝ :=
  ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin m => ℓ.val < k), (1 / 2 : ℝ) ^ (ℓ.val + 1) * bitR b ℓ

def consP (lam ν : ℝ) (k : ℕ) (b : Fin m → Fin 2) : Prop :=
  valk k b - ν ≤ lam ∧ lam ≤ valk k b + (1 / 2 : ℝ) ^ k + ν

lemma bitR_bounds (b : Fin m → Fin 2) (ℓ : Fin m) : 0 ≤ bitR b ℓ ∧ bitR b ℓ ≤ 1 := by
  unfold bitR
  constructor
  · positivity
  · have : (b ℓ : ℕ) ≤ 1 := Nat.lt_succ_iff.mp (b ℓ).isLt
    exact_mod_cast this

lemma valk_zero (b : Fin m → Fin 2) : valk 0 b = 0 := by
  unfold valk; simp

lemma valk_update (k : ℕ) (hk : k < m) (b : Fin m → Fin 2) (a : Fin 2) :
    valk k (Function.update b ⟨k, hk⟩ a) = valk k b := by
  unfold valk bitR
  apply Finset.sum_congr rfl
  intro ℓ hℓ
  simp only [Finset.mem_filter] at hℓ
  rw [Function.update_of_ne]
  intro h; rw [h] at hℓ; simp at hℓ

lemma valk_succ (k : ℕ) (hk : k < m) (b : Fin m → Fin 2) :
    valk (k + 1) b = valk k b + (1 / 2 : ℝ) ^ (k + 1) * bitR b ⟨k, hk⟩ := by
  unfold valk
  rw [Finset.sum_filter, Finset.sum_filter]
  have : ∀ ℓ : Fin m, (if ℓ.val < k + 1 then (1 / 2 : ℝ) ^ (ℓ.val + 1) * bitR b ℓ else 0) =
      (if ℓ.val < k then (1 / 2 : ℝ) ^ (ℓ.val + 1) * bitR b ℓ else 0) +
      (if ℓ = ⟨k, hk⟩ then (1 / 2 : ℝ) ^ (k + 1) * bitR b ⟨k, hk⟩ else 0) := by
    intro ℓ
    by_cases h1 : ℓ.val < k
    · have h2 : ℓ ≠ ⟨k, hk⟩ := by intro h; rw [h] at h1; simp at h1
      rw [if_pos (by omega), if_pos h1, if_neg h2, add_zero]
    · by_cases h3 : ℓ = ⟨k, hk⟩
      · subst h3; simp
      · have : ¬ ℓ.val < k + 1 := by
          intro h; apply h3; ext; simp; omega
        rw [if_neg this, if_neg h1, if_neg h3, add_zero]
  rw [Finset.sum_congr rfl (fun ℓ _ => this ℓ), Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]

lemma midpoint_eq_valk (k : ℕ) (hk : k < m) (b : Fin m → Fin 2) :
    AdiabaticQPE.midpoint ⟨k, hk⟩ b = valk k b + (1 / 2 : ℝ) ^ (k + 1) := by
  unfold AdiabaticQPE.midpoint valk
  congr 1

lemma valBits_eq_valk (b : Fin m → Fin 2) : valBits b = valk m b := by
  unfold valBits valk
  rw [Finset.filter_true_of_mem (fun ℓ _ => ℓ.isLt)]

lemma bitR_update (k : ℕ) (hk : k < m) (b : Fin m → Fin 2) (a : Fin 2) :
    bitR (Function.update b ⟨k, hk⟩ a) ⟨k, hk⟩ = ((a : ℕ) : ℝ) := by
  unfold bitR; simp

lemma consP_zero (lam ν : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) (hν : 0 ≤ ν)
    (b : Fin m → Fin 2) : consP lam ν 0 b := by
  unfold consP; rw [valk_zero]; constructor <;> norm_num <;> linarith

lemma consP_update (lam ν : ℝ) (k : ℕ) (hk : k < m) (b : Fin m → Fin 2) (a : Fin 2) :
    consP lam ν k (Function.update b ⟨k, hk⟩ a) ↔ consP lam ν k b := by
  unfold consP; rw [valk_update]

lemma consP_mono (lam ν : ℝ) (k : ℕ) (hk : k < m) (b : Fin m → Fin 2) :
    consP lam ν (k + 1) b → consP lam ν k b := by
  unfold consP
  rw [valk_succ k hk]
  have hb := bitR_bounds b ⟨k, hk⟩
  have hp : (0 : ℝ) < (1 / 2) ^ (k + 1) := by positivity
  have hpk : (1 / 2 : ℝ) ^ k = 2 * (1 / 2) ^ (k + 1) := by rw [pow_succ]; ring
  rintro ⟨h1, h2⟩
  constructor <;> nlinarith

lemma consP_pair (lam ν : ℝ) (hν : 0 ≤ ν) (k : ℕ) (hk : k < m) (b : Fin m → Fin 2) :
    consP lam ν k b → consP lam ν (k + 1) (Function.update b ⟨k, hk⟩ 0) ∨
      consP lam ν (k + 1) (Function.update b ⟨k, hk⟩ 1) := by
  unfold consP
  rw [valk_succ k hk, valk_succ k hk, valk_update, valk_update, bitR_update, bitR_update]
  have hpk : (1 / 2 : ℝ) ^ k = 2 * (1 / 2) ^ (k + 1) := by rw [pow_succ]; ring
  rintro ⟨h1, h2⟩
  by_cases hl : lam ≤ valk k b + (1 / 2 : ℝ) ^ (k + 1)
  · left
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one,
      add_zero]
    constructor <;> linarith
  · right
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one,
      add_zero]
    push_neg at hl; constructor <;> linarith

/-- On a consistent prefix whose extension is inconsistent, the stage is resolved and the
chosen bit is the wrong one. -/
lemma consP_wrong (lam ν : ℝ) (hν : 0 ≤ ν) (hν4 : ν ≤ 1 / 4) (k : ℕ) (hk : k < m)
    (b : Fin m → Fin 2) (h1 : consP lam ν k b) (h2 : ¬ consP lam ν (k + 1) b) :
    ν < |lam - AdiabaticQPE.midpoint ⟨k, hk⟩ b| ∧ |lam - AdiabaticQPE.midpoint ⟨k, hk⟩ b| ≤ 1 ∧
    ((0 < lam - AdiabaticQPE.midpoint ⟨k, hk⟩ b ∧ b ⟨k, hk⟩ = 0) ∨
      (lam - AdiabaticQPE.midpoint ⟨k, hk⟩ b < 0 ∧ b ⟨k, hk⟩ = 1)) := by
  unfold consP at h1 h2
  rw [valk_succ k hk] at h2
  rw [midpoint_eq_valk k hk]
  have hpk : (1 / 2 : ℝ) ^ k = 2 * (1 / 2) ^ (k + 1) := by rw [pow_succ]; ring
  have hp : (0 : ℝ) < (1 / 2) ^ (k + 1) := by positivity
  have hp2 : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 2 := by norm_num
  obtain ⟨h1a, h1b⟩ := h1
  have hbk : b ⟨k, hk⟩ = 0 ∨ b ⟨k, hk⟩ = 1 := by
    generalize b ⟨k, hk⟩ = x; fin_cases x <;> simp
  rcases hbk with hb | hb
  · have hbit : bitR b ⟨k, hk⟩ = 0 := by unfold bitR; rw [hb]; simp
    rw [hbit, mul_zero, add_zero] at h2
    have hgt : lam > valk k b + (1 / 2) ^ (k + 1) + ν := by
      by_contra hc; push_neg at hc; exact h2 ⟨h1a, hc⟩
    have hpos : 0 < lam - (valk k b + (1 / 2) ^ (k + 1)) := by linarith
    rw [abs_of_pos hpos]
    refine ⟨by linarith, by linarith, Or.inl ⟨hpos, hb⟩⟩
  · have hbit : bitR b ⟨k, hk⟩ = 1 := by unfold bitR; rw [hb]; simp
    rw [hbit, mul_one] at h2
    have hlt : lam < valk k b + (1 / 2) ^ (k + 1) - ν := by
      by_contra hc; push_neg at hc
      exact h2 ⟨by linarith, by linarith⟩
    have hneg : lam - (valk k b + (1 / 2) ^ (k + 1)) < 0 := by linarith
    rw [abs_of_neg hneg]
    refine ⟨by linarith, by linarith, Or.inr ⟨hneg, hb⟩⟩

lemma consP_valid (lam ε : ℝ) (b : Fin m → Fin 2) (hε : (1 / 2 : ℝ) ^ m ≤ ε)
    (h : consP lam ((1 / 2 : ℝ) ^ (m + 1)) m b) : |centerEst b - lam| ≤ ε := by
  unfold consP at h
  unfold centerEst
  rw [valBits_eq_valk]
  have hpk : (1 / 2 : ℝ) ^ m = 2 * (1 / 2) ^ (m + 1) := by rw [pow_succ]; ring
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

end cons
end T2aux


namespace T2aux
open AdiabaticQPE

lemma choose_Cq (q c : ℝ) (hq : 1 < q) (hc : 0 < c) :
    ∃ Cq' : ℝ, 1 ≤ Cq' ∧ ∀ Cq : ℝ, Cq' ≤ Cq → ∀ L : ℝ, 1 ≤ L →
      L ≤ c * (Cq * L * Real.log (Real.exp 1 + L) ^ q) /
        Real.log (Real.exp 1 + Cq * L * Real.log (Real.exp 1 + L) ^ q) ^ q := by
  refine ⟨max 1 (2 * (3 * q + 1) ^ (2 * q) / c ^ 2), le_max_left _ _, ?_⟩
  intro κ hκ L hL
  have hκ1 : 1 ≤ κ := (le_max_left _ _).trans hκ
  have hκ2 : 2 * (3 * q + 1) ^ (2 * q) / c ^ 2 ≤ κ := (le_max_right _ _).trans hκ
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have heL : 0 < Real.exp 1 + L := by linarith
  set ℓ := Real.log (Real.exp 1 + L) with hℓ
  have hℓ1 : 1 ≤ ℓ := by rw [hℓ, Real.le_log_iff_exp_le heL]; linarith
  have hℓle : ℓ ≤ Real.exp 1 + L := by
    rw [hℓ]; exact (Real.log_le_sub_one_of_pos heL).trans (by linarith)
  set A := κ * L * ℓ ^ q with hA
  have hA0 : 0 < A := by positivity
  -- step 1
  have h1 : Real.exp 1 + A ≤ 2 * κ * (Real.exp 1 + L) ^ (1 + q) := by
    have hpow : (Real.exp 1 + L) ^ (1 + q) = (Real.exp 1 + L) * (Real.exp 1 + L) ^ q := by
      rw [Real.rpow_add heL, Real.rpow_one]
    have hq1 : ℓ ^ q ≤ (Real.exp 1 + L) ^ q := Real.rpow_le_rpow (by linarith) hℓle (by linarith)
    have hb : 1 ≤ (Real.exp 1 + L) ^ q := Real.one_le_rpow (by linarith) (by linarith)
    have hA1 : A ≤ κ * (Real.exp 1 + L) ^ (1 + q) := by
      rw [hA, hpow]
      have : L ≤ Real.exp 1 + L := by linarith
      calc κ * L * ℓ ^ q ≤ κ * (Real.exp 1 + L) * (Real.exp 1 + L) ^ q := by gcongr
        _ = _ := by ring
    have hA2 : Real.exp 1 ≤ κ * (Real.exp 1 + L) ^ (1 + q) := by
      rw [hpow]
      have h00 : (Real.exp 1 + L) ≤ (Real.exp 1 + L) * (Real.exp 1 + L) ^ q :=
        le_mul_of_one_le_right (by linarith) hb
      have h000 : (Real.exp 1 + L) * (Real.exp 1 + L) ^ q ≤
          κ * ((Real.exp 1 + L) * (Real.exp 1 + L) ^ q) :=
        le_mul_of_one_le_left (by positivity) hκ1
      linarith
    linarith
  -- step 2
  have hlog2k : 0 ≤ Real.log (2 * κ) := Real.log_nonneg (by linarith)
  have h2 : Real.log (Real.exp 1 + A) ≤ (Real.log (2 * κ) + 1 + q) * ℓ := by
    calc Real.log (Real.exp 1 + A) ≤ Real.log (2 * κ * (Real.exp 1 + L) ^ (1 + q)) :=
          Real.log_le_log (by positivity) h1
      _ = Real.log (2 * κ) + (1 + q) * ℓ := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow heL]
      _ ≤ _ := by nlinarith
  have hlogA0 : 0 ≤ Real.log (Real.exp 1 + A) := Real.log_nonneg (by linarith)
  -- step 3
  have h3 : Real.log (Real.exp 1 + A) ^ q ≤ (Real.log (2 * κ) + 1 + q) ^ q * ℓ ^ q := by
    rw [← Real.mul_rpow (by positivity) (by linarith)]
    exact Real.rpow_le_rpow hlogA0 h2 (by linarith)
  -- step 5
  have h5 : (Real.log (2 * κ) + 1 + q) ^ q ≤ c * κ := by
    have hε : 0 < 1 / (2 * q) := by positivity
    have hl := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ 2 * κ) hε
    set w := (2 * κ) ^ (1 / (2 * q)) with hw
    have hw1 : 1 ≤ w := Real.one_le_rpow (by linarith) hε.le
    have hlw : Real.log (2 * κ) ≤ 2 * q * w := by
      have e : w / (1 / (2 * q)) = 2 * q * w := by field_simp
      rw [e] at hl; exact hl
    have hsum : Real.log (2 * κ) + 1 + q ≤ (3 * q + 1) * w := by nlinarith
    have hwq : w ^ q = Real.sqrt (2 * κ) := by
      rw [hw, ← Real.rpow_mul (by linarith), Real.sqrt_eq_rpow]
      congr 1; field_simp
    calc (Real.log (2 * κ) + 1 + q) ^ q ≤ ((3 * q + 1) * w) ^ q :=
          Real.rpow_le_rpow (by linarith) hsum (by linarith)
      _ = (3 * q + 1) ^ q * Real.sqrt (2 * κ) := by
          rw [Real.mul_rpow (by linarith) (by linarith), hwq]
      _ ≤ c * κ := by
          have hs : Real.sqrt (2 * κ) * Real.sqrt (2 * κ) = 2 * κ :=
            Real.mul_self_sqrt (by linarith)
          have hs0 : 0 ≤ Real.sqrt (2 * κ) := Real.sqrt_nonneg _
          have hB : 0 < (3 * q + 1) ^ q := by positivity
          have hB2 : ((3 * q + 1) ^ q) ^ 2 = (3 * q + 1) ^ (2 * q) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; ring_nf
          -- (3q+1)^q √(2κ) ≤ c κ  ⟸  ((3q+1)^q)^2 * 2κ ≤ c^2 κ^2
          have hk2 : 2 * ((3 * q + 1) ^ q) ^ 2 ≤ c ^ 2 * κ := by
            rw [hB2]; rw [div_le_iff₀ (by positivity)] at hκ2; linarith
          have hsq : ((3 * q + 1) ^ q * Real.sqrt (2 * κ)) ^ 2 ≤ (c * κ) ^ 2 := by
            have : ((3 * q + 1) ^ q * Real.sqrt (2 * κ)) ^ 2 =
                ((3 * q + 1) ^ q) ^ 2 * (2 * κ) := by rw [mul_pow, sq (Real.sqrt _), hs]
            rw [this]; nlinarith
          by_contra hcon
          push_neg at hcon
          have := mul_lt_mul'' hcon hcon (by positivity) (by positivity)
          nlinarith
  -- conclusion
  have hden : 0 < Real.log (Real.exp 1 + A) ^ q := by
    apply Real.rpow_pos_of_pos
    apply Real.log_pos; linarith
  rw [le_div_iff₀ hden]
  have hℓq : 0 < ℓ ^ q := by positivity
  calc L * Real.log (Real.exp 1 + A) ^ q ≤ L * ((Real.log (2 * κ) + 1 + q) ^ q * ℓ ^ q) := by
        gcongr
    _ ≤ L * ((c * κ) * ℓ ^ q) := by gcongr
    _ = c * A := by rw [hA]; ring

end T2aux


namespace T2aux
open AdiabaticQPE

lemma half_pow_le_eps {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) : (1 / 2 : ℝ) ^ qpeBits ε ≤ ε := by
  have h1 : Real.logb 2 (1 / ε) ≤ (qpeBits ε : ℝ) := Nat.le_ceil _
  have h2 : (2 : ℝ) ^ Real.logb 2 (1 / ε) ≤ (2 : ℝ) ^ (qpeBits ε : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
  rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_natCast] at h2
  rw [_root_.one_div_pow, div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ hε] at h2
  linarith

end T2aux

open AdiabaticQPE T2aux in
theorem solution (q : ℝ) (hq : 1 < q) (F : ℝ → ℝ) (hF : IsDCClock q F) :
    ∃ C₀' Cq' : ℝ, 0 < C₀' ∧ 0 < Cq' ∧ ∀ C₀ Cq : ℝ, C₀' ≤ C₀ → Cq' ≤ Cq →
      ∃ K : ℝ, 0 < K ∧
        ∀ (d : ℕ) (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian),
          (∀ i, 0 ≤ hH.eigenvalues i ∧ hH.eigenvalues i < 1) →
          ∀ ε δ : ℝ, 0 < ε → ε ≤ 1 / 2 → 0 < δ → δ < 1 →
            (∀ ψ : Fin d → ℂ, vecNorm ψ = 1 →
              ∀ U : Fin (qpeBits ε) → ℝ →
                  Matrix (Fin d × (Fin (qpeBits ε) → Fin 2)) (Fin d × (Fin (qpeBits ε) → Fin 2)) ℂ,
                (∀ j, IsPropagator
                  (fun t => stageHam H j (rcSchedule (qpeNu ε) F (qpeA q C₀ Cq ε δ) t)) (U j)
                  (Tstage (qpeNu ε) (qpeA q C₀ Cq ε δ))) →
                vecNorm (failProj hH (qpeBits ε) ε *ᵥ
                  (qpeEvolution U (Tstage (qpeNu ε) (qpeA q C₀ Cq ε δ)) *ᵥ initState ψ)) ≤
                  Real.sqrt δ) ∧
            (qpeBits ε : ℝ) * Tstage (qpeNu ε) (qpeA q C₀ Cq ε δ) ≤
              K * (Real.log (1 / ε) / ε) *
                (1 + Real.log (1 / δ) + Real.log (Real.log (Real.exp 1 / ε))) *
                Real.log (Real.exp 1 + Real.log (1 / δ) + Real.log (Real.log (Real.exp 1 / ε))) ^ q := by
  classical
  obtain ⟨C, c, hC, hc, hth1⟩ := AdiabaticQPE.theorem_1 q hq F hF
  obtain ⟨Cq', hCq'1, hCq'⟩ := choose_Cq q c hq hc
  refine ⟨max 1 C, Cq', by positivity, by linarith, ?_⟩
  intro C₀ Cq hC₀ hCq
  have hC₀1 : 1 ≤ C₀ := (le_max_left _ _).trans hC₀
  have hC₀C : C ≤ C₀ := (le_max_right _ _).trans hC₀
  have hCq1 : 1 ≤ Cq := by linarith
  obtain ⟨K, hK, hKb⟩ := time_bound q hq C₀ Cq hC₀1 (by linarith)
  refine ⟨K, hK, ?_⟩
  intro d H hH hspec ε δ hε hε2 hδ hδ1
  refine ⟨?_, hKb ε δ hε hε2 hδ hδ1⟩
  intro ψ hψ U hU
  -- basic quantities
  set ν := qpeNu ε with hνdef
  set A := qpeA q C₀ Cq ε δ with hAdef
  set T := Tstage ν A with hTdef
  have hm1 : (1 : ℝ) ≤ (qpeBits ε) := by exact_mod_cast qpeBits_ge_one hε hε2
  have hνpos : 0 < ν := by rw [hνdef]; unfold qpeNu; positivity
  have hν4 : ν ≤ 1 / 4 := by
    rw [hνdef]; unfold qpeNu
    calc (1 / 2 : ℝ) ^ (qpeBits ε + 1) ≤ (1 / 2) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by
            have := qpeBits_ge_one hε hε2; omega)
      _ = 1 / 4 := by norm_num
  set L := 1 + Real.log (C₀ * ((qpeBits ε) : ℝ) / Real.sqrt δ) with hL
  have hsq : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hsq1 : Real.sqrt δ ≤ 1 := by rw [Real.sqrt_le_one]; linarith
  have hX1 : 1 ≤ C₀ * ((qpeBits ε) : ℝ) / Real.sqrt δ := by rw [le_div_iff₀ hsq]; nlinarith
  have hL1 : 1 ≤ L := by
    have := Real.log_nonneg hX1; rw [hL]; linarith
  have hAeq : A = Cq * L * Real.log (Real.exp 1 + L) ^ q := rfl
  have hlogeL : 1 ≤ Real.log (Real.exp 1 + L) := by
    rw [Real.le_log_iff_exp_le (by positivity)]; linarith
  have hA1 : 1 ≤ A := by
    rw [hAeq]
    have : 1 ≤ Real.log (Real.exp 1 + L) ^ q := Real.one_le_rpow hlogeL (by linarith)
    have h2 : 1 ≤ Cq * L := by nlinarith
    nlinarith
  have hT : 0 ≤ T := by
    rw [hTdef]; unfold Tstage; rw [rcAction_one _ hνpos]; positivity
  -- leakage constant
  set β := C * Real.exp (-(c * A / Real.log (Real.exp 1 + A) ^ q)) with hβdef
  have hβ0 : 0 ≤ β := by positivity
  have hβle : ((qpeBits ε) : ℝ) * β ≤ Real.sqrt δ := by
    have h1 := hCq' Cq hCq L hL1
    rw [← hAeq] at h1
    have h2 : β ≤ C * Real.exp (-L) := by
      rw [hβdef]; gcongr
    have h3 : Real.exp (-L) = Real.exp (-1) * (Real.sqrt δ / (C₀ * (qpeBits ε))) := by
      rw [hL, neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log (by positivity)]
      field_simp
    have he1 : Real.exp (-1) ≤ 1 := by rw [Real.exp_le_one_iff]; norm_num
    have hm0 : (0 : ℝ) < (qpeBits ε) := by linarith
    calc ((qpeBits ε) : ℝ) * β ≤ (qpeBits ε) * (C * (Real.exp (-1) * (Real.sqrt δ / (C₀ * (qpeBits ε))))) := by
          rw [← h3]; gcongr
      _ = (C / C₀) * Real.exp (-1) * Real.sqrt δ := by field_simp
      _ ≤ 1 * 1 * Real.sqrt δ := by
          have hCC : C / C₀ ≤ 1 := by rw [div_le_one (by linarith)]; exact hC₀C
          apply mul_le_mul_of_nonneg_right _ hsq.le
          exact mul_le_mul hCC he1 (by positivity) (by norm_num)
      _ = Real.sqrt δ := by ring
  have hmβ2 : ((qpeBits ε) : ℝ) * β ^ 2 ≤ δ := by
    have hm0 : (0 : ℝ) < (qpeBits ε) := by linarith
    have : (((qpeBits ε) : ℝ) * β) ^ 2 ≤ δ := by
      calc (((qpeBits ε) : ℝ) * β) ^ 2 ≤ Real.sqrt δ ^ 2 := by gcongr
        _ = δ := Real.sq_sqrt hδ.le
    have h2 : ((qpeBits ε) : ℝ) * β ^ 2 ≤ (((qpeBits ε) : ℝ) * β) ^ 2 := by
      rw [mul_pow]; nlinarith [sq_nonneg β]
    linarith
  -- eigen data
  set v : Fin d → Fin d → ℂ := fun i => ⇑(hH.eigenvectorBasis i) with hvdef
  have hv1 : ∀ i, star (v i) ⬝ᵥ v i = 1 := by
    intro i; have := eig_orth hH i i; simpa using this
  have hvH : ∀ i, H *ᵥ v i = ((hH.eigenvalues i : ℝ) : ℂ) • v i := by
    intro i
    rw [hvdef]; simp only
    rw [hH.mulVec_eigenvectorBasis i]
    funext x; simp [Complex.real_smul]
  have hUp : ∀ j, IsPropagator (fun t => stageHam H j (rcSchedule ν F A t)) (U j) T := hU
  -- coefficients
  set cc : Fin d → ℂ := fun i => hH.eigenvectorBasis.repr (WithLp.toLp 2 ψ) i with hcc
  have hψsum : ∀ x, ψ x = ∑ i, cc i * v i x := by
    intro x
    have h := hH.eigenvectorBasis.sum_repr (WithLp.toLp 2 ψ)
    have h2 := congrArg (fun y : EuclideanSpace ℂ (Fin d) => (WithLp.ofLp y) x) h
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, WithLp.ofLp_toLp] at h2
    rw [← h2]
  have hpars : ∑ i, Complex.normSq (cc i) = 1 := by
    have h1 : ‖hH.eigenvectorBasis.repr (WithLp.toLp 2 ψ)‖ ^ 2 =
        ‖(WithLp.toLp 2 ψ : EuclideanSpace ℂ (Fin d))‖ ^ 2 := by
      rw [LinearIsometryEquiv.norm_map]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h1
    have h2 : ∑ i, ‖(WithLp.toLp 2 ψ : EuclideanSpace ℂ (Fin d)) i‖ ^ 2 = 1 := by
      have : vecNorm ψ ^ 2 = 1 := by rw [hψ]; norm_num
      unfold vecNorm at this
      rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))] at this
      rw [← this]
      apply Finset.sum_congr rfl; intro x _
      rw [Complex.normSq_eq_norm_sq]
    rw [h2] at h1
    rw [← h1]
    apply Finset.sum_congr rfl; intro i _
    rw [Complex.normSq_eq_norm_sq]
  set s : ℂ := (((Real.sqrt (2 ^ (qpeBits ε)))⁻¹ : ℝ) : ℂ) with hs
  have hamp0 : ∀ i b, amp U T (v i) 0 b = 1 := by
    intro i b; unfold amp; simp
  have hinit : initState ψ = ∑ i, ∑ b, (cc i * s * amp U T (v i) 0 b) • ybl (v i) b := by
    funext p
    simp only [initState, plusState, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ybl, hamp0,
      mul_one]
    rw [hψsum p.1, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_eq_single p.2]
    · simp [hs]; ring
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  have hevol : qpeEvolution U T *ᵥ initState ψ =
      ∑ i, ∑ b, (cc i * s * amp U T (v i) (qpeBits ε) b) • ybl (v i) b := by
    rw [hinit, mulVec_sum]
    apply Finset.sum_congr rfl; intro i _
    exact evol_amp H hH (rcSchedule ν F A) U T hT hUp (v i) (hv1 i) (hH.eigenvalues i) (hvH i)
      (cc i * s)
  have hfail : failProj hH (qpeBits ε) ε *ᵥ (qpeEvolution U T *ᵥ initState ψ) =
      ∑ i, ∑ b, ((cc i * s * amp U T (v i) (qpeBits ε) b) *
        (if |centerEst b - hH.eigenvalues i| ≤ ε then 0 else 1)) • ybl (v i) b := by
    rw [hevol, mulVec_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [mulVec_sum]
    apply Finset.sum_congr rfl; intro b _
    rw [mulVec_smul, failProj_mulVec_ybl hH ε i b, smul_smul]
  -- probabilities
  set p : Fin d → Fin (qpeBits ε) → (Fin (qpeBits ε) → Fin 2) → ℝ :=
    fun i j b => Complex.normSq (wfac U T (v i) j b) / 2 with hpdef
  have hprob : ∀ i b, Complex.normSq (s * amp U T (v i) (qpeBits ε) b) = ∏ j, p i j b := by
    intro i b
    rw [Complex.normSq_mul]
    have hsn : Complex.normSq s = 1 / 2 ^ (qpeBits ε) := by
      rw [hs, Complex.normSq_ofReal, ← sq, inv_pow, Real.sq_sqrt (by positivity), one_div]
    have hamp : amp U T (v i) (qpeBits ε) b = ∏ j, wfac U T (v i) j b := by
      unfold amp; apply Finset.prod_congr rfl; intro j _; simp [j.isLt]
    rw [hsn, hamp, map_prod]
    simp only [hpdef, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, one_div]
    rw [mul_comm, inv_pow, one_mul]
  -- tree bound for each eigencomponent
  have htree : ∀ i, ∑ b, (if consP (hH.eigenvalues i) ν (qpeBits ε) b then 0 else ∏ j, p i j b) ≤
      (qpeBits ε) * β ^ 2 := by
    intro i
    apply tree_bound (p i) (consP (hH.eigenvalues i) ν) (β ^ 2) (sq_nonneg β)
    · intro j b; simp only [hpdef]; exact div_nonneg (Complex.normSq_nonneg _) (by norm_num)
    · intro j b
      have hP := blk_isPropagator H hH j (rcSchedule ν F A) (U j) T (hUp j) (v i) (hv1 i)
        (hH.eigenvalues i) (hvH i) b
      have h2 := propagator_plus_norm _ _ T hT (fun t _ => hDelta_isHermitian _ _) hP
      simp only [hpdef, wfac, Vc, blk_update_self, Function.update_self]
      linarith
    · intro j k b a hjk
      simp only [hpdef]
      rw [wfac_update_gt H hH (rcSchedule ν F A) U T hT hUp (v i) (hv1 i) (hH.eigenvalues i)
        (hvH i) j k hjk b a]
    · intro b; exact consP_zero _ _ (hspec i).1 (hspec i).2 hνpos.le b
    · intro k hk b a; exact consP_update _ _ k hk b a
    · intro k hk b; exact consP_mono _ _ k hk b
    · intro k hk b h1 h2
      obtain ⟨hΔ1, hΔ2, hcond⟩ := consP_wrong _ _ hνpos.le hν4 k hk b h1 h2
      have hP := blk_isPropagator H hH ⟨k, hk⟩ (rcSchedule ν F A) (U ⟨k, hk⟩) T (hUp _) (v i)
        (hv1 i) (hH.eigenvalues i) (hvH i) b
      have hb1 := hth1 ν hνpos (by linarith) _ hΔ1 hΔ2 A hA1 _ hP
      have hw := wrong_amp_le _ (blk (U ⟨k, hk⟩) (v i) ⟨k, hk⟩ b T) (b ⟨k, hk⟩) hcond
      have hsn0 : 0 ≤ specNorm ((1 - groundProj2 (hDelta (hH.eigenvalues i -
          AdiabaticQPE.midpoint ⟨k, hk⟩ b) 1)) * blk (U ⟨k, hk⟩) (v i) ⟨k, hk⟩ b T *
          groundProj2 (hDelta (hH.eigenvalues i - AdiabaticQPE.midpoint ⟨k, hk⟩ b) 0)) :=
        norm_nonneg _
      have hsq2 : specNorm ((1 - groundProj2 (hDelta (hH.eigenvalues i -
          AdiabaticQPE.midpoint ⟨k, hk⟩ b) 1)) * blk (U ⟨k, hk⟩) (v i) ⟨k, hk⟩ b T *
          groundProj2 (hDelta (hH.eigenvalues i - AdiabaticQPE.midpoint ⟨k, hk⟩ b) 0)) ^ 2 ≤
          β ^ 2 := pow_le_pow_left₀ hsn0 hb1 2
      simp only [hpdef, wfac, Vc]
      linarith
    · intro k hk b h; exact consP_pair _ _ hνpos.le k hk b h
  -- assemble
  rw [hfail]
  have hsqn := vecNorm_sq_sum hH (fun i b => (cc i * s * amp U T (v i) (qpeBits ε) b) *
    (if |centerEst b - hH.eigenvalues i| ≤ ε then 0 else 1))
  have hε' : (1 / 2 : ℝ) ^ (qpeBits ε) ≤ ε := half_pow_le_eps hε hε2
  have hle : ∑ i, ∑ b, Complex.normSq ((cc i * s * amp U T (v i) (qpeBits ε) b) *
      (if |centerEst b - hH.eigenvalues i| ≤ ε then 0 else 1)) ≤ δ := by
    calc ∑ i, ∑ b, Complex.normSq ((cc i * s * amp U T (v i) (qpeBits ε) b) *
          (if |centerEst b - hH.eigenvalues i| ≤ ε then 0 else 1))
        ≤ ∑ i, Complex.normSq (cc i) *
            ∑ b, (if consP (hH.eigenvalues i) ν (qpeBits ε) b then 0 else ∏ j, p i j b) := by
          apply Finset.sum_le_sum; intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum; intro b _
          have hsplit : Complex.normSq ((cc i * s * amp U T (v i) (qpeBits ε) b) *
              (if |centerEst b - hH.eigenvalues i| ≤ ε then (0 : ℂ) else 1)) =
              Complex.normSq (cc i) * (Complex.normSq (s * amp U T (v i) (qpeBits ε) b) *
                Complex.normSq (if |centerEst b - hH.eigenvalues i| ≤ ε then (0 : ℂ) else 1)) := by
            rw [← Complex.normSq_mul, ← Complex.normSq_mul]; ring_nf
          rw [hsplit, hprob]
          apply mul_le_mul_of_nonneg_left _ (Complex.normSq_nonneg _)
          by_cases hcb : consP (hH.eigenvalues i) ν (qpeBits ε) b
          · have hv := consP_valid (hH.eigenvalues i) ε b hε' hcb
            rw [if_pos hv, if_pos hcb]; simp
          · rw [if_neg hcb]
            have hP : 0 ≤ ∏ j, p i j b := Finset.prod_nonneg
              (fun j _ => div_nonneg (Complex.normSq_nonneg _) (by norm_num))
            split_ifs <;> simp [hP]
      _ ≤ ∑ i, Complex.normSq (cc i) * ((qpeBits ε) * β ^ 2) := by
          apply Finset.sum_le_sum; intro i _
          exact mul_le_mul_of_nonneg_left (htree i) (Complex.normSq_nonneg _)
      _ = (qpeBits ε) * β ^ 2 := by rw [← Finset.sum_mul, hpars, one_mul]
      _ ≤ δ := hmβ2
  rw [← hsqn] at hle
  have h0 : 0 ≤ vecNorm (∑ i, ∑ b, ((cc i * s * amp U T (v i) (qpeBits ε) b) *
      (if |centerEst b - hH.eigenvalues i| ≤ ε then 0 else 1)) • ybl (v i) b) := Real.sqrt_nonneg _
  exact Real.le_sqrt_of_sq_le hle
