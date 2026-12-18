-- Prove2me | solution 1 for ShortPathDequant.lemma_5_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:52:50.375756+00:00
-- url     : https://prove2.me/submissions/87493d86-1026-428d-934a-f57ec8b732f7

import Mathlib
import Definitions.hex_dc.hex_01.Def_ShortPathDequant_Basic
import Definitions.hex_c5.hex_0b.Def_ShortPathDequant_Framework
import Definitions.hex_f3.hex_24.Def_ShortPathDequant_Homog
import Theorems.hex_d2.hex_0d.Thm_ShortPathDequant_lemma_5_1
import Theorems.hex_f6.hex_e9.Thm_ShortPathDequant_proposition_3_2

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

open ShortPathDequant
open Filter Topology
/-- **Lemma 5.2** (Lower bound on the successful set in the correlated-pair regime),
arXiv:2604.12131v1, p. 25 (PDF 27).

Fix `k ≥ 1` and `η ∈ (0, 1)`. There are `g = o(n)` (depending only on `k, η`) and `n₀` such that
for all `n ≥ n₀`, every homogeneous degree-`k` objective `H ≢ 0` on `{−1, 1}^n` and every optimum
`x*`: `|S^ns_η| ≥ 2^{h(q_η)n − g(n)}`. -/
theorem solution (k : ℕ) (hk : 1 ≤ k) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ g : ℕ → ℝ, IsLittleON g ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ P : HomogPoly n k,
      (∃ x, P.eval x ≠ 0) → ∀ xstar : Cube n, P.eval xstar = Hmin P.eval →
        (2 : ℝ) ^ (h (qEta k η) * n - g n) ≤ (nsSuccessfulSet k P.eval η xstar).card := by
  classical
  obtain ⟨Cc, hCc, n₁, h51⟩ := lemma_5_1 k hk η hη0 hη1
  set q := qEta k η with hqdef
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨fun n => Cc * (n : ℝ) ^ ((2 : ℝ) / 3) + Real.logb 2 (2 * n), ?_, max n₁ 45, ?_⟩
  · -- `g = o(n)`
    unfold IsLittleON
    have h1 : Tendsto (fun n : ℕ => Cc * (n : ℝ) ^ ((2 : ℝ) / 3) / n) atTop (𝓝 0) := by
      have h := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
        tendsto_natCast_atTop_atTop).const_mul Cc
      simp only [mul_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      simp only [Function.comp]
      rw [mul_div_assoc, show (-(1 / 3 : ℝ)) = (2 / 3 : ℝ) - 1 by norm_num, Real.rpow_sub hn',
        Real.rpow_one]
    have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ) / n) atTop (𝓝 0) := by
      have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      refine (h.comp tendsto_natCast_atTop_atTop).congr fun n => ?_
      simp
    have h3 : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    have h4 := ((h3.const_mul (Real.log 2)).add hlog).const_mul (1 / Real.log 2)
    simp only [mul_zero, add_zero] at h4
    have h5 := h1.add h4
    simp only [add_zero] at h5
    refine h5.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (n : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [Real.logb, Real.log_mul (by norm_num) hn']
    field_simp
  · intro n hn P hP xstar hxstar
    have hn1 : n₁ ≤ n := le_of_max_le_left hn
    have hn45 : 45 ≤ n := le_of_max_le_right hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    obtain ⟨-, hpm, htail⟩ := h51 n hn1
    set qn := qEtaN k n η with hqndef
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hY0 : 0 ≤ 1 - η + η / n := by
      have : 0 ≤ η / n := by positivity
      linarith
    have hY1 : 1 - η + η / n ≤ 1 := by
      have : η / n ≤ η := by
        rw [div_le_iff₀ hnR]
        have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
        nlinarith
      linarith
    have hX0 : 0 ≤ (1 - η + η / n) ^ ((1 : ℝ) / k) := Real.rpow_nonneg hY0 _
    have hX1 : (1 - η + η / n) ^ ((1 : ℝ) / k) ≤ 1 := Real.rpow_le_one hY0 hY1 (by positivity)
    have hqn0 : 0 ≤ qn := by rw [hqndef, qEtaN]; linarith
    have hqn1 : qn ≤ 1 := by rw [hqndef, qEtaN]; linarith
    have h32 := proposition_3_2 hk P hP xstar hxstar qn hqn0 hqn1 η hη0 hη1
    have hrho : (1 - 2 * qn) ^ k = 1 - η + η / n := by
      rw [hqndef, qEtaN, show 1 - 2 * ((1 - (1 - η + η / ↑n) ^ ((1 : ℝ) / ↑k)) / 2)
        = (1 - η + η / ↑n) ^ ((1 : ℝ) / ↑k) by ring, ← Real.rpow_natCast,
        ← Real.rpow_mul hY0]
      rw [show (1 : ℝ) / k * k = 1 by field_simp, Real.rpow_one]
    have hprob : 1 / (n : ℝ) ≤ flipProb qn (univ.filter fun t =>
        P.eval (odot xstar t) ≤ (1 - η) * Hmin P.eval) := by
      have e : 1 - (1 - (1 - 2 * qn) ^ k) / η = 1 / n := by
        rw [hrho]
        field_simp
        ring
      rw [← e]
      exact h32
    set E := (typicalShell k n η).filter fun t => P.eval (odot xstar t) ≤ (1 - η) * Hmin P.eval
      with hE
    have hw0 : ∀ t : Cube n, 0 ≤ flipWeight qn t := fun t => by
      unfold flipWeight
      exact mul_nonneg (pow_nonneg hqn0 _) (pow_nonneg (by linarith) _)
    have hF : flipProb qn (univ.filter fun t =>
        P.eval (odot xstar t) ≤ (1 - η) * Hmin P.eval)
        ≤ flipProb qn E + flipProb qn (univ.filter fun t => t ∉ typicalShell k n η) := by
      unfold flipProb
      have hsub : (univ.filter fun t => P.eval (odot xstar t) ≤ (1 - η) * Hmin P.eval)
          ⊆ E ∪ (univ.filter fun t => t ∉ typicalShell k n η) := by
        intro t ht
        rw [Finset.mem_filter] at ht
        rw [Finset.mem_union, hE, Finset.mem_filter, Finset.mem_filter]
        by_cases hts : t ∈ typicalShell k n η
        · left; exact ⟨hts, ht.2⟩
        · right; exact ⟨Finset.mem_univ _, hts⟩
      have hui := Finset.sum_union_inter (s₁ := E)
        (s₂ := univ.filter fun t => t ∉ typicalShell k n η) (f := flipWeight qn)
      have hnn : 0 ≤ ∑ t ∈ E ∩ (univ.filter fun t => t ∉ typicalShell k n η), flipWeight qn t :=
        Finset.sum_nonneg fun t _ => hw0 t
      have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => hw0 t)
      linarith
    set B := (2 : ℝ) ^ (-(h q * n) + Cc * (n : ℝ) ^ ((2 : ℝ) / 3)) with hB
    have hBpos : 0 < B := Real.rpow_pos_of_pos two_pos _
    have hEbound : flipProb qn E ≤ E.card * B := by
      unfold flipProb
      calc ∑ t ∈ E, flipWeight qn t ≤ ∑ _t ∈ E, B :=
            Finset.sum_le_sum fun t ht => (hpm t (Finset.filter_subset _ _ ht)).2
        _ = E.card * B := by rw [Finset.sum_const, nsmul_eq_mul]
    have hinj : Function.Injective (odot xstar) := by
      intro t1 t2 h12
      funext i
      have := congrFun h12 i
      simp only [odot] at this
      cases hx : xstar i <;> rw [hx] at this <;> simpa using this
    have hS : (nsSuccessfulSet k P.eval η xstar).card = E.card :=
      Finset.card_image_of_injective _ hinj
    -- the tail is small
    have hsmall : 2 * Real.exp (-2 * (n : ℝ) ^ ((1 : ℝ) / 3)) ≤ 1 / (2 * n) := by
      set x := 2 * (n : ℝ) ^ ((1 : ℝ) / 3) with hx
      have hx0 : 0 ≤ x := by positivity
      have hfac := Real.pow_div_factorial_le_exp x hx0 6
      have hx6 : x ^ 6 = 64 * (n : ℝ) ^ 2 := by
        rw [hx, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 3)), ← Real.rpow_mul hnR.le]
        norm_num
      rw [hx6] at hfac
      have h6 : ((6 : ℕ).factorial : ℝ) = 720 := by norm_num [Nat.factorial]
      rw [h6] at hfac
      have hn45R : (45 : ℝ) ≤ n := by exact_mod_cast hn45
      have hexp : 4 * (n : ℝ) ≤ Real.exp x := by nlinarith
      rw [show -2 * (n : ℝ) ^ ((1 : ℝ) / 3) = -x by rw [hx]; ring, Real.exp_neg]
      have h4n : (0 : ℝ) < 4 * n := by positivity
      have hinv : (Real.exp x)⁻¹ ≤ (4 * (n : ℝ))⁻¹ := inv_anti₀ h4n hexp
      calc 2 * (Real.exp x)⁻¹ ≤ 2 * (4 * (n : ℝ))⁻¹ := by linarith
        _ = 1 / (2 * n) := by field_simp; ring
    have hmain : 1 / (2 * n) ≤ E.card * B := by
      have h1 : 1 / (2 * (n : ℝ)) = 1 / n - 1 / (2 * n) := by field_simp; ring
      linarith [hprob, hF, hEbound, htail, hsmall]
    rw [hS]
    have e1 : (2 : ℝ) ^ (h q * n - (Cc * (n : ℝ) ^ ((2 : ℝ) / 3) + Real.logb 2 (2 * n)))
        = 1 / (2 * n) / B := by
      rw [hB, show h q * n - (Cc * (n : ℝ) ^ ((2 : ℝ) / 3) + Real.logb 2 (2 * n))
          = -(-(h q * n) + Cc * (n : ℝ) ^ ((2 : ℝ) / 3)) - Real.logb 2 (2 * n) by ring,
        Real.rpow_sub two_pos, Real.rpow_logb two_pos (by norm_num) (by positivity),
        Real.rpow_neg two_pos.le]
      field_simp
    show (2 : ℝ) ^ (h q * n - (Cc * (n : ℝ) ^ ((2 : ℝ) / 3) + Real.logb 2 (2 * n))) ≤ E.card
    rw [e1, div_le_iff₀ hBpos]
    exact hmain
