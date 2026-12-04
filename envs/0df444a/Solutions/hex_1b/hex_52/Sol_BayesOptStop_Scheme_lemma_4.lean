-- Prove2me | solution 1 for BayesOptStop.Scheme.lemma_4
-- status  : ACCEPTED   (disprove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:02:08.002309+00:00
-- url     : https://prove2.me/submissions/df9d69e1-9fcf-460f-a53b-60cb3542662b

import Mathlib
import Definitions.hex_fc.hex_5a.Def_BayesOptStop_Scheme_Improvement
import Definitions.hex_c8.hex_16.Def_BayesOptStop_Scheme_Machine

open MeasureTheory
open BayesOptStop BayesOptStop.Scheme

open Classical in
theorem solution : ¬ (
    ∃ C : ℝ, 0 < C ∧ ∃ P : Program, Admissible P ∧
      ∀ (K m n : ℕ), 0 < K → 0 < m → 0 < n →
      ∀ I : Instance K m n, I.Valid → I.Standing →
      ∀ o : Oracle, I.OracleAdmissible o →
      ∀ (α₀ ε δ : ℝ), 0 < α₀ → α₀ < 1 → 0 < ε → ε < 1 → 0 < δ → δ < 1 →
      ∀ (j t : ℕ), 1 ≤ t → t ≤ n → ∀ ω : Fin n → Fin m,
        (0 < I.cylProb t ω →
          ENNReal.ofReal (1 - δ) ≤ uniformTape {u |
            (1 - ε) * I.Zseq α₀ j t ω ≤ output P [] o (I.inputZ α₀ ε δ j t ω) u ∧
              output P [] o (I.inputZ α₀ ε δ j t ω) u ≤ I.Zseq α₀ j t ω}) ∧
        ∀ u : ℕ → ℝ, TapeInSupport u →
          HaltsWithin P [] o (I.inputZ α₀ ε δ j t ω) u
              (C * ((2 : ℝ) ^ 19) ^ (j ^ 2) * ((K : ℝ) * m * (n : ℝ) ^ (j + 1)) *
                ((α₀ * ε) ^ (2 * j + 2))⁻¹ * ((j : ℝ) + Real.log (n / (α₀ * δ * ε))) ^ (j + 1)) ∧
            HaltsWithin P [] o (I.inputZ α₀ ε δ j t ω) u
              (C * ((2 : ℝ) ^ (j ^ 2) * ((K : ℝ) * m * n / (α₀ * ε * δ)) ^ (j + 1)) ^ C)) := by
  rintro ⟨C, hC, P, _, H⟩
  let I : Instance 1 1 1 := ⟨fun _ => 1, fun _ => 1, fun _ _ => 1⟩
  have hprob : ∀ ω, I.prob ω = 1 := by
    intro ω; simp [Instance.prob, I]
  have hpm : ∀ ω, I.pathMax ω = 1 := by
    intro ω; simp [Instance.pathMax, Instance.X, I]
  have hag : ∀ t ω ω', I.Agree t ω ω' := by
    intro t ω ω' x _; rfl
  have hcyl : ∀ t ω, I.cylProb t ω = 1 := by
    intro t ω
    unfold Instance.cylProb
    rw [Finset.filter_true_of_mem (fun x _ => hag t ω x)]
    simp [hprob]
  have hV : I.Valid := by
    refine ⟨fun _ => by simp [I], fun _ => by simp [I], by simp [I], fun _ _ => by simp [I], fun _ => by simp [I]⟩
  have hS : I.Standing := by
    intro t _ _ ω _
    have : I.condExp I.pathMax t ω = 1 := by
      unfold Instance.condExp
      rw [hcyl, Finset.filter_true_of_mem (fun x _ => hag t ω x)]
      simp [hprob, hpm]
    rw [this]; exact one_pos
  have hex : ∃ o : Oracle, I.OracleAdmissible o := by
    refine ⟨⟨fun l _ => I.histNext (List.replicate l.length 0) 0,
      fun l => I.histValue (List.replicate l.length 0)⟩, fun l _ _ => ?_⟩
    have hrep : List.replicate l.length (0 : Fin 1) = l :=
      (List.eq_replicate_iff.2 ⟨rfl, fun b _ => Subsingleton.elim _ _⟩).symm
    have hrep' : ∀ L : List ℤ, L.length = l.length → List.replicate L.length (0 : Fin 1) = l := by
      intro L h; rw [h]; exact hrep
    refine ⟨congrArg I.histValue (hrep' _ (by simp)), fun _ q => ?_⟩
    obtain rfl : q = 0 := Subsingleton.elim _ _
    exact congrArg (fun h => I.histNext h 0) (hrep' _ (by simp))
  obtain ⟨o, ho⟩ := hex
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = min (1/16) (1 / (12 * (C + 1))) := ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ lt_min (by norm_num) (by positivity)
  have hs1 : s ≤ 1/16 := hs ▸ min_le_left _ _
  have hs2 : s ≤ 1 / (12 * (C + 1)) := hs ▸ min_le_right _ _
  have ha0 : 0 < Real.exp (-s) := Real.exp_pos _
  have ha1 : Real.exp (-s) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have h := H 1 1 1 one_pos one_pos one_pos I hV hS o ho (Real.exp (-s)) (Real.exp (-s))
    (Real.exp (-s)) ha0 ha1 ha0 ha1 ha0 ha1 0 1 le_rfl le_rfl (fun _ => 0)
  obtain ⟨k, hk, hh⟩ := (h.2 (fun _ => 1/2) (fun _ => by constructor <;> norm_num)).1
  have hlog : Real.log (((1 : ℕ) : ℝ) / (Real.exp (-s) * Real.exp (-s) * Real.exp (-s))) = 3 * s := by
    rw [← Real.exp_add, ← Real.exp_add, Nat.cast_one, one_div, ← Real.exp_neg, Real.log_exp]
    ring
  have hinv : ((Real.exp (-s) * Real.exp (-s)) ^ (2 * 0 + 2))⁻¹ = Real.exp (4 * s) := by
    rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1; push_cast; ring
  rw [hlog, hinv] at hk
  have hexp : Real.exp (4 * s) < 2 := by
    have h4 : 4 * s ≤ 1/4 := by linarith
    have := Real.exp_bound_div_one_sub_of_interval (x := 4 * s) (by linarith) (by linarith)
    refine this.trans_lt ?_
    rw [div_lt_iff₀ (by linarith)]; linarith
  have hCs : C * s * 12 < 1 := by
    have : C * s ≤ C * (1 / (12 * (C + 1))) := mul_le_mul_of_nonneg_left hs2 hC.le
    have e : C * (1 / (12 * (C + 1))) * 12 = C / (C + 1) := by field_simp
    have : C / (C + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
    nlinarith
  have hB : (k : ℝ) < 1 := by
    refine hk.trans_lt ?_
    simp only [Nat.cast_one, zero_add, pow_zero, mul_one, one_pow, pow_one, Nat.cast_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    have h1 : C * Real.exp (4 * s) * (3 * s) ≤ C * 2 * (3 * s) := by
      have := hexp.le
      gcongr
    nlinarith
  have hk0 : k = 0 := by
    have : k < 1 := by exact_mod_cast hB
    omega
  subst hk0
  simp [run, Instance.inputZ, initState] at hh
