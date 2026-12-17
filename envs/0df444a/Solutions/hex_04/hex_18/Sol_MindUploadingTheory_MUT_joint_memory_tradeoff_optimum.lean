-- Prove2me | solution 1 for MindUploadingTheory.MUT_joint_memory_tradeoff_optimum
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-13T08:07:52.871154+00:00
-- url     : https://prove2.me/submissions/8d5774b8-aaf8-4342-a5f1-29e0dac0eb88

import Definitions.hex_84.hex_68.Def_MUT_MemoryBarrierTradeoff
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
open scoped BigOperators
open MindUploadingTheory

namespace P2MJoint

lemma rate_nonneg (a tau E : ℝ) (htau : 0 < tau) : 0 ≤ MUT_escapeRate a tau E := by
  unfold MUT_escapeRate
  exact div_nonneg (Real.exp_pos _).le htau.le

lemma load_nonneg (a tau T E : ℝ) (n : ℕ) (htau : 0 < tau) (hT : 0 < T) :
    0 ≤ MUT_windowLoad a tau T n E := by
  unfold MUT_windowLoad
  exact mul_nonneg (rate_nonneg a tau E htau) (div_nonneg hT.le (Nat.cast_nonneg n))

lemma load_anti (a tau T : ℝ) (n : ℕ) (ha : 0 < a) (htau : 0 < tau) (hT : 0 < T)
    {E1 E2 : ℝ} (h : E1 ≤ E2) :
    MUT_windowLoad a tau T n E2 ≤ MUT_windowLoad a tau T n E1 := by
  unfold MUT_windowLoad MUT_escapeRate
  apply mul_le_mul_of_nonneg_right _ (div_nonneg hT.le (Nat.cast_nonneg n))
  apply div_le_div_of_nonneg_right _ htau.le
  apply Real.exp_le_exp.mpr
  have : E1 / a ≤ E2 / a := div_le_div_of_nonneg_right h ha.le
  have e1 : -E1 / a = -(E1 / a) := by ring
  have e2 : -E2 / a = -(E2 / a) := by ring
  rw [e1, e2]; linarith

lemma g_anti {L1 L2 : ℝ} (h1 : 0 ≤ L1) (h : L1 ≤ L2) :
    Real.exp (-L2) * (1 + L2) ≤ Real.exp (-L1) * (1 + L1) := by
  have hd : 0 ≤ L2 - L1 := by linarith
  have hexp : 1 + (L2 - L1) ≤ Real.exp (L2 - L1) := by
    have := Real.add_one_le_exp (L2 - L1); linarith
  have h1' : 0 ≤ 1 + L1 := by linarith
  have key : 1 + L2 ≤ (1 + L1) * Real.exp (L2 - L1) := by
    calc 1 + L2 ≤ (1 + L1) * (1 + (L2 - L1)) := by nlinarith
      _ ≤ (1 + L1) * Real.exp (L2 - L1) := mul_le_mul_of_nonneg_left hexp h1'
  have e : Real.exp (-L1) = Real.exp (-L2) * Real.exp (L2 - L1) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e]
  calc Real.exp (-L2) * (1 + L2) ≤ Real.exp (-L2) * ((1 + L1) * Real.exp (L2 - L1)) :=
        mul_le_mul_of_nonneg_left key (Real.exp_pos _).le
    _ = Real.exp (-L2) * Real.exp (L2 - L1) * (1 + L1) := by ring

lemma failure_anti (a tau T : ℝ) (n : ℕ) (ha : 0 < a) (htau : 0 < tau) (hT : 0 < T)
    {E1 E2 : ℝ} (h : E1 ≤ E2) :
    MUT_correctedFailure a tau T n E2 ≤ MUT_correctedFailure a tau T n E1 := by
  unfold MUT_correctedFailure
  have hl := load_anti a tau T n ha htau hT h
  have h0 := load_nonneg a tau T E2 n htau hT
  have hg := g_anti h0 hl
  have hnn : 0 ≤ Real.exp (-MUT_windowLoad a tau T n E1) * (1 + MUT_windowLoad a tau T n E1) :=
    mul_nonneg (Real.exp_pos _).le (by linarith [load_nonneg a tau T E1 n htau hT])
  have := pow_le_pow_left₀ hnn hg n
  linarith

lemma write_iff (a tau u q E W : ℝ) (ha : 0 < a) (htau : 0 < tau) (hu : 0 < u)
    (hq0 : 0 < q) (hq1 : q < 1) :
    MUT_writeFailure a tau u E W ≤ q ↔ E - W ≤ a * Real.log (u / (tau * (-Real.log q))) := by
  have hc : 0 < -Real.log q := by
    have := Real.log_neg hq0 hq1; linarith
  set c := -Real.log q with hcdef
  have hD : 0 < u / (tau * c) := div_pos hu (mul_pos htau hc)
  set D := u / (tau * c) with hDdef
  unfold MUT_writeFailure MUT_escapeRate
  rw [show Real.exp (-(Real.exp (-(E - W) / a) / tau * u)) ≤ q ↔
      -(Real.exp (-(E - W) / a) / tau * u) ≤ Real.log q from
    (Real.le_log_iff_exp_le hq0).symm]
  have hinv : Real.exp (-Real.log D) = tau * c / u := by
    rw [Real.exp_neg, Real.exp_log hD, hDdef, inv_div]
  have step1 : (-(Real.exp (-(E - W) / a) / tau * u) ≤ Real.log q) ↔
      (tau * c / u ≤ Real.exp (-(E - W) / a)) := by
    have e1 : Real.log q = -c := by linarith
    rw [e1, neg_le_neg_iff, div_mul_eq_mul_div, le_div_iff₀ htau, div_le_iff₀ hu]
    constructor <;> intro h <;> linarith
  rw [step1, ← hinv, Real.exp_le_exp]
  have e : -(E - W) / a = -((E - W) / a) := by ring
  rw [e]
  constructor
  · intro h
    have : (E - W) / a ≤ Real.log D := by linarith
    rw [div_le_iff₀ ha] at this; linarith
  · intro h
    have : (E - W) / a ≤ Real.log D := by
      rw [div_le_iff₀ ha]; linarith
    linarith

lemma be_eq (s : ℝ) : MUT_binaryEntropy s = Real.binEntropy s / Real.log 2 := by
  unfold MUT_binaryEntropy Real.binEntropy
  rw [Real.log_inv, Real.log_inv]
  ring


lemma feas_le (a tau T u Wmax Emin p q : ℝ) (n : ℕ) (ha : 0 < a) (htau : 0 < tau) (hu : 0 < u)
    (hq0 : 0 < q) (hq1 : q < 1) {E W : ℝ}
    (hf : MUT_memoryFeasible a tau T u Wmax Emin p q n E W) :
    E - W ≤ MUT_barrierCeiling a tau u Wmax q - Wmax ∧ E ≤ MUT_barrierCeiling a tau u Wmax q := by
  obtain ⟨h0, hW0, hWm, hEm, hl, hc, hw⟩ := hf
  have := (write_iff a tau u q E W ha htau hu hq0 hq1).mp hw
  unfold MUT_barrierCeiling
  constructor <;> linarith

end P2MJoint

open P2MJoint in
theorem solution (a tau T u Wmax Emin p q : ℝ) (n : ℕ)
    (ha : 0 < a) (htau : 0 < tau) (hT : 0 < T) (hu : 0 < u)
    (hW : 0 ≤ Wmax) (hEmin : 0 < Emin) (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hn : 0 < n) :
    let Estar := MUT_barrierCeiling a tau u Wmax q
    ((∃ E W, MUT_memoryFeasible a tau T u Wmax Emin p q n E W) ↔
      Emin ≤ Estar - Wmax ∧ MUT_windowLoad a tau T n Estar ≤ Real.log 2 ∧
        MUT_correctedFailure a tau T n Estar ≤ p) ∧
    (MUT_memoryFeasible a tau T u Wmax Emin p q n Estar Wmax →
      ∀ E W, MUT_memoryFeasible a tau T u Wmax Emin p q n E W →
        MUT_syndromeHeat a tau T n Estar ≤ MUT_syndromeHeat a tau T n E) := by
  intro Estar
  have hfe : ∀ E W, MUT_memoryFeasible a tau T u Wmax Emin p q n E W →
      Emin ≤ Estar - Wmax ∧ E ≤ Estar ∧ MUT_windowLoad a tau T n Estar ≤ Real.log 2 ∧
        MUT_correctedFailure a tau T n Estar ≤ p := by
    intro E W hf
    obtain ⟨h1, h2⟩ := feas_le a tau T u Wmax Emin p q n ha htau hu hq0 hq1 hf
    obtain ⟨h0, hW0, hWm, hEm, hl, hc, hw⟩ := hf
    refine ⟨by linarith, h2, ?_, ?_⟩
    · exact (load_anti a tau T n ha htau hT h2).trans hl
    · exact (failure_anti a tau T n ha htau hT h2).trans hc
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨E, W, hf⟩
    obtain ⟨h1, -, h3, h4⟩ := hfe E W hf
    exact ⟨h1, h3, h4⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨Estar, Wmax, ?_, hW, le_rfl, h1, h2, h3, ?_⟩
    · linarith
    · have hE : Estar = MUT_barrierCeiling a tau u Wmax q := rfl
      have hle : Estar - Wmax ≤ a * Real.log (u / (tau * (-Real.log q))) := by
        rw [hE]; unfold MUT_barrierCeiling; linarith
      exact (write_iff a tau u q Estar Wmax ha htau hu hq0 hq1).mpr hle
  · intro _ E W hf
    obtain ⟨-, hEle, hl, -⟩ := hfe E W hf
    obtain ⟨h0, hW0, hWm, hEm, hlE, hcE, hw⟩ := hf
    have hlE' : MUT_windowLoad a tau T n Estar ≤ MUT_windowLoad a tau T n E :=
      load_anti a tau T n ha htau hT hEle
    have hL0 := load_nonneg a tau T Estar n htau hT
    have hs0 : 0 ≤ 1 - Real.exp (-(MUT_windowLoad a tau T n Estar)) := by
      have : Real.exp (-(MUT_windowLoad a tau T n Estar)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; linarith
      linarith
    have hsle : 1 - Real.exp (-(MUT_windowLoad a tau T n Estar)) ≤
        1 - Real.exp (-(MUT_windowLoad a tau T n E)) := by
      have := Real.exp_le_exp.mpr (by linarith : -(MUT_windowLoad a tau T n E) ≤
        -(MUT_windowLoad a tau T n Estar))
      linarith
    have hshalf : 1 - Real.exp (-(MUT_windowLoad a tau T n E)) ≤ 2⁻¹ := by
      have h2 : Real.exp (-Real.log 2) ≤ Real.exp (-(MUT_windowLoad a tau T n E)) :=
        Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_neg, Real.exp_log (by norm_num)] at h2
      linarith
    have hmono := Real.binEntropy_strictMonoOn.monotoneOn
      (⟨hs0, hsle.trans hshalf⟩ : (1 - Real.exp (-(MUT_windowLoad a tau T n Estar))) ∈ Set.Icc (0:ℝ) 2⁻¹)
      (⟨hs0.trans hsle, hshalf⟩ : (1 - Real.exp (-(MUT_windowLoad a tau T n E))) ∈ Set.Icc (0:ℝ) 2⁻¹)
      hsle
    unfold MUT_syndromeHeat
    rw [be_eq, be_eq]
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact div_le_div_of_nonneg_right hmono hl2.le

