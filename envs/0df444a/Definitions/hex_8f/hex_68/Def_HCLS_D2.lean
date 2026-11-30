-- Prove2me | Definitions.hex_8f.hex_68.Def_HCLS_D2
-- name    : HCLS_D2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:44:26.031074+00:00
-- url     : https://prove2.me/theorems/8f68f87d-93d7-4d18-be4d-621be3b12f61
-- title:
--   HCLS factory library, part 2
-- statement:
--   Part 2 of the factory-loop library for the hard-core local sampler: the loop invariant of the factory subroutine (the potential functions J and Phi measuring the remaining expected output and cost), the restart, end-of-scan and pop identities, and the initialization lemma establishing the invariant at entry.
-- source:
--   Library for: Thomas Chen, Perfect Local Sampling and Subquadratic Counting below the Hard-Core Uniqueness Threshold, STOC 2027 submission #462, Theorem 1 (simplified rational-coefficient factory).

import Definitions.hex_62.hex_24.Def_HCLS_D1

set_option maxHeartbeats 1000000

section
namespace HCLS
namespace FAC
open HardCoreLocalSampling.Local Finset

section Bounds
variable (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (hs : Standing Δ lam) (hI : ValidInput I Δ)
  (κ Ψ : ℕ → ℝ) (hκ : ∀ f, 0 ≤ κ f) (hΨ : ∀ f, 0 ≤ Ψ f) (lb j : ℕ) (c₀ : Config)

include hs hI in
theorem cT_abs (c : Config) (hinv : Inv Δ lam I lb j c₀ c) (hjt : j < c.N 810) :
    |cT Δ lam I c (c.N 810 - 1)| ≤ 1 := by
  obtain ⟨-, -, -, -, h813, -, -, -, htop⟩ := hinv
  obtain ⟨t0, t1, t2, t3, -⟩ := htop hjt
  unfold cT
  split_ifs with h0 h1 h2
  · obtain ⟨hN, -⟩ := t0 h0
    exact (node_facts Δ lam I hs hI _ _ _ hN).2.2.2.2.2.1
  · have hok := t1 (by omega)
    have hg := (FrOK_facts Δ lam I hs hI c _ hok).2.1
    have hq := t2 h1
    obtain ⟨hN, -⟩ := hok
    have nf := node_facts Δ lam I hs hI _ _ _ hN
    rw [← hq] at nf
    obtain ⟨w0, w1⟩ := wT_facts c ⟨nf.2.2.2.2.2.2.2.1, nf.2.2.2.2.2.2.2.2.1⟩
    rw [abs_mul, abs_of_nonneg w0]
    exact mul_le_one₀ w1 (abs_nonneg _) (samp_abs hg _ _)
  · simp
  · have hok := t1 h0
    exact samp_abs (FrOK_facts Δ lam I hs hI c _ hok).2.1 _ _

include hs hI in
theorem Pi_abs (c : Config) (hinv : Inv Δ lam I lb j c₀ c) : |Pi Δ lam I j c| ≤ 1 := by
  unfold Pi
  rw [abs_mul]
  apply mul_le_one₀ _ (abs_nonneg _)
  · split_ifs with h
    · exact cT_abs Δ lam I hs hI lb j c₀ c hinv h
    · simp
  rw [Finset.abs_prod]
  apply Finset.prod_le_one (fun _ _ => abs_nonneg _)
  intro f hf
  rw [Finset.mem_Ico] at hf
  exact cN_abs Δ lam I hs hI c f (hinv.2.2.2.2.2.2.2.1 f hf.1 (by omega)).1

theorem sgn_abs (n : ℕ) : |sgn n| = 1 := by unfold sgn; split_ifs <;> simp

include hs hI in
theorem Jv_mem (c : Config) (hinv : Inv Δ lam I lb j c₀ c) :
    0 ≤ Jv Δ lam I j c ∧ Jv Δ lam I j c ≤ 1 := by
  have h := Pi_abs Δ lam I hs hI lb j c₀ c hinv
  have h2 : |sgn (c.N 811) * Pi Δ lam I j c| ≤ 1 := by rw [abs_mul, sgn_abs, one_mul]; exact h
  rw [abs_le] at h2
  unfold Jv; constructor <;> linarith [h2.1, h2.2]

include hs hI hκ hΨ in
theorem φN_nonneg (c : Config) (f : ℕ) (h : FrOK Δ lam I c f) : 0 ≤ φN Δ lam κ Ψ c f := by
  have hg := (FrOK_facts Δ lam I hs hI c f h).2.1
  unfold φN
  have := itt_ge hg (frCur Δ c f - 1) 1
  have := mm_nonneg hg (frCur Δ c f - 1) 1
  have := hκ f; have := hΨ (f + 1)
  positivity

include hs hI hκ hΨ in
theorem φT_nonneg (c : Config) (hinv : Inv Δ lam I lb j c₀ c) (hjt : j < c.N 810) :
    0 ≤ φT Δ lam κ Ψ c (c.N 810 - 1) := by
  obtain ⟨-, -, -, -, h813, -, -, -, htop⟩ := hinv
  obtain ⟨t0, t1, t2, t3, -⟩ := htop hjt
  unfold φT
  split_ifs with h0 h1 h2
  · exact hΨ _
  · have hok := t1 (by omega)
    have hg := (FrOK_facts Δ lam I hs hI c _ hok).2.1
    have hq := t2 h1
    obtain ⟨hN, -⟩ := hok
    have nf := node_facts Δ lam I hs hI _ _ _ hN
    rw [← hq] at nf
    obtain ⟨w0, -⟩ := wT_facts c ⟨nf.2.2.2.2.2.2.2.1, nf.2.2.2.2.2.2.2.2.1⟩
    have := it00_nonneg hg; have := m00_nonneg hg
    have := hκ (c.N 810 - 1); have := hΨ (c.N 810 - 1 + 1)
    positivity
  · exact hκ _
  · have hok := t1 h0
    have hg := (FrOK_facts Δ lam I hs hI c _ hok).2.1
    have := itt_ge hg (c.N 814) (c.N 815)
    have := mm_nonneg hg (c.N 814) (c.N 815)
    have := hκ (c.N 810 - 1); have := hΨ (c.N 810 - 1 + 1)
    positivity

include hs hI hκ hΨ in
theorem Phi_nonneg (c : Config) (hinv : Inv Δ lam I lb j c₀ c) : 0 ≤ Phi Δ lam κ Ψ j c := by
  unfold Phi
  apply add_nonneg
  · apply Finset.sum_nonneg; intro f hf; rw [Finset.mem_Ico] at hf
    exact φN_nonneg Δ lam I hs hI κ Ψ hκ hΨ c f (hinv.2.2.2.2.2.2.2.1 f hf.1 (by omega)).1
  · split_ifs with h
    · exact φT_nonneg Δ lam I hs hI κ Ψ hκ hΨ lb j c₀ c hinv h
    · exact le_rfl

end Bounds

theorem sgn_flip (σ : ℕ) (h : σ ≤ 1) : sgn (1 - σ) = - sgn σ := by
  unfold sgn; interval_cases σ <;> simp

theorem fresh_J (s R zF0 a b w s00 ε : ℝ) (hab : (1 - a) * w = b)
    (hid : a * ε + b * s00 = zF0) :
    a * ((1 + s * ε * R) / 2) + (1 - a) * ((1 + s * R * (w * s00)) / 2) = (1 + s * R * zF0) / 2 := by
  rw [← hid]
  have : (1 - a) * (s * R * (w * s00)) = s * R * (b * s00) := by rw [← hab]; ring
  linear_combination this / 2

theorem fresh_Phi (Sg κ0 Ψ0 Ψ1 a b w it m ItQ' g : ℝ) (hκ : 0 ≤ κ0) (hΨ1 : 0 ≤ Ψ1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hab : (1 - a) * w = b) (hit : b * it ≤ ItQ')
    (hm : b * m ≤ 1 - g / 2) (hΨ : κ0 * (3 + ItQ') + (1 - g / 2) * Ψ1 ≤ Ψ0) :
    κ0 + a * Sg + (1 - a) * (Sg + (2 * κ0 + w * (κ0 * it + m * Ψ1))) ≤ Sg + Ψ0 := by
  have e : (1 - a) * (w * (κ0 * it + m * Ψ1)) = κ0 * (b * it) + (b * m) * Ψ1 := by
    rw [show (1 - a) * (w * (κ0 * it + m * Ψ1)) = ((1 - a) * w) * (κ0 * it + m * Ψ1) by ring, hab]
    ring
  have h1 : κ0 * (b * it) ≤ κ0 * ItQ' := mul_le_mul_of_nonneg_left hit hκ
  have h2 : (b * m) * Ψ1 ≤ (1 - g / 2) * Ψ1 := mul_le_mul_of_nonneg_right hm hΨ1
  nlinarith

end FAC
end HCLS

end

section
namespace HCLS
namespace FAC
open HardCoreLocalSampling.Local Finset

def BernP (c₁ c' : Config) : Prop :=
  RegFrame [bBern] [] c₁ c' ∧ MemEq c₁ c' ∧ c'.N (blk bBern 2) ≤ 1

theorem BernP_set (c₁ : Config) (b : ℕ) (hb : b ≤ 1) : BernP c₁ (setN c₁ 402 b) := by
  refine ⟨⟨fun i hi _ => ?_, fun i _ => ⟨rfl, rfl⟩, rfl⟩, ⟨rfl, rfl, rfl⟩, ?_⟩
  swap
  · show (setN c₁ 402 b).N 402 ≤ 1; simp [setN, hb]
  have : i ≠ 402 := by intro h; subst h; simp at hi
  simp [setN, Function.update_of_ne this]

theorem lab_setN (lb : ℕ) (c : Config) (r v : ℕ) (h : LabOK lb c) : LabOK lb (setN c r v) := h

theorem lab_alldone {O : Oracle} {Δ lb : ℕ} (hO : OracleOK O Δ lb) (S : Stmt) (n : ℕ)
    (c : Config) (hc : LabOK lb c) : AllDone (LabOK lb) (sem O noExt S n c) := by
  unfold AllDone
  exact rules_All_imp _ (LabOK_sem hO S n c hc) (fun r hr => by
    cases r with
    | done c' => exact hr
    | part c' => trivial)

section Step
variable (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (κ Ψ : ℕ → ℝ) (lb j : ℕ) (c₀ : Config)
  (node : Stmt) (Qb : ℕ) (Kw Kb : ℕ → ℕ)

def StepOK (c : Config) : Prop :=
  ∃ c₁, DExec I.oracle noExt (fcPre node) ((Cond.njlt 800 810).after c) c₁ ∧
    c₁.N 400 ≤ c₁.N 401 ∧ 0 < c₁.N 401 ∧ c₁.N 401 ≤ Qb ∧
    c₁.word ≤ c.word + Kw (c.N 810) ∧ c₁.bit ≤ c.bit + Kb (c.N 810) ∧ LabOK lb c₁ ∧
    ∃ (J1 J0 F1 F0 : ℝ) (V1 V0 : Prop),
      (∀ c', BernP c₁ c' → LabOK lb c' → ∃ c'', DExec I.oracle noExt fcPost c' c'' ∧
        Inv Δ lam I lb j c₀ c'' ∧ c''.word ≤ c'.word + Kw (c.N 810) ∧
        c''.bit ≤ c'.bit + Kb (c.N 810) ∧
        Jv Δ lam I j c'' = (if c'.N 402 = 1 then J1 else J0) ∧
        Phi Δ lam κ Ψ j c'' = (if c'.N 402 = 1 then F1 else F0) ∧
        (Valid Δ j c'' ↔ (if c'.N 402 = 1 then V1 else V0))) ∧
      (Valid Δ j c → (0 < c₁.N 400 → V1) ∧ (c₁.N 400 < c₁.N 401 → V0) ∧
        ((c₁.N 400 : ℝ) / c₁.N 401) * J1 + (1 - (c₁.N 400 : ℝ) / c₁.N 401) * J0 =
          Jv Δ lam I j c ∧
        κ (c.N 810 - 1) + ((c₁.N 400 : ℝ) / c₁.N 401) * F1 +
          (1 - (c₁.N 400 : ℝ) / c₁.N 401) * F0 ≤ Phi Δ lam κ Ψ j c)

end Step

theorem mix_le (p q : ℕ) (hq : 0 < q) (hpq : p ≤ q) (J1 J0 J : ℝ) (h1 : 0 ≤ J1 ∧ J1 ≤ 1)
    (h0 : 0 ≤ J0 ∧ J0 ≤ 1) (V1 V0 : Prop) [Decidable V1] [Decidable V0] (hV1 : 0 < p → V1)
    (hV0 : p < q → V0) (hJ : (p : ℝ) / q * J1 + (1 - (p : ℝ) / q) * J0 = J) (F1 F0 : ENNReal) :
    (p : ENNReal) / q * (if V1 then ENNReal.ofReal J1 * F1 + ENNReal.ofReal (1 - J1) * F0 else ⊤) +
      ((q - p : ℕ) : ENNReal) / q *
        (if V0 then ENNReal.ofReal J0 * F1 + ENNReal.ofReal (1 - J0) * F0 else ⊤) ≤
      ENNReal.ofReal J * F1 + ENNReal.ofReal (1 - J) * F0 := by
  have e1 : (p : ENNReal) / q *
      (if V1 then ENNReal.ofReal J1 * F1 + ENNReal.ofReal (1 - J1) * F0 else ⊤) =
      (p : ENNReal) / q * (ENNReal.ofReal J1 * F1 + ENNReal.ofReal (1 - J1) * F0) := by
    by_cases hp : p = 0
    · subst hp; simp
    · rw [if_pos (hV1 (by omega))]
  have e0 : ((q - p : ℕ) : ENNReal) / q *
      (if V0 then ENNReal.ofReal J0 * F1 + ENNReal.ofReal (1 - J0) * F0 else ⊤) =
      ((q - p : ℕ) : ENNReal) / q * (ENNReal.ofReal J0 * F1 + ENNReal.ofReal (1 - J0) * F0) := by
    by_cases hp : q - p = 0
    · rw [hp]; simp
    · rw [if_pos (hV0 (by omega))]
  have hw0 : 0 ≤ (p : ℝ) / q := by positivity
  have hw1 : (p : ℝ) / q ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hq)]; exact_mod_cast hpq
  rw [e1, e0, div_ofReal p q hq, sub_div_ofReal p q hq hpq,
    mix_val _ _ _ hw0 hw1 h1.1 h1.2 h0.1 h0.2, hJ]

section Law
variable (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (hs : Standing Δ lam) (hI : ValidInput I Δ)
  (κ Ψ : ℕ → ℝ) (lb j : ℕ) (c₀ : Config) (node bern : Stmt) (Qb : ℕ) (Kw Kb : ℕ → ℕ)

open Classical in

noncomputable def Xlaw (F1 F0 : ENNReal) (c : Config) : ENNReal :=
  if Inv Δ lam I lb j c₀ c ∧ Valid Δ j c then
    ENNReal.ofReal (Jv Δ lam I j c) * F1 + ENNReal.ofReal (1 - Jv Δ lam I j c) * F0
  else ⊤

theorem Inv_charge (c : Config) (w b : ℕ) :
    Inv Δ lam I lb j c₀ (c.charge w b) ↔ Inv Δ lam I lb j c₀ c := Iff.rfl

theorem Xlaw_charge (F1 F0 : ENNReal) (c : Config) (w b : ℕ) :
    Xlaw Δ lam I lb j c₀ F1 F0 (c.charge w b) = Xlaw Δ lam I lb j c₀ F1 F0 c := rfl

include hs hI in
theorem fac_law_loop (hO : OracleOK I.oracle Δ lb) (hb : BernSpec bern)
    (hstep : ∀ c, Inv Δ lam I lb j c₀ c → j < c.N 810 → StepOK Δ lam I κ Ψ lb j c₀ node Qb Kw Kb c)
    (f : Config → ENNReal) (hf : Insens bsFac [blk bFac 3] (fb Δ j) f) (c : Config) :
    Ep I.oracle noExt (.loop (.njlt 800 810) (fcBody node bern))
      (fun c' => f (exec I.oracle (fun _ => false) noExt c' (.ncopy 803 811))) c ≤
      Xlaw Δ lam I lb j c₀ (f (setN c₀ 803 1)) (f (setN c₀ 803 0)) c := by
  classical
  obtain ⟨-, Cb, -, hbern⟩ := hb
  set F1 := f (setN c₀ 803 1)
  set F0 := f (setN c₀ 803 0)
  refine Ep_loop_park (.njlt 800 810) (fcBody node bern) _ (Xlaw Δ lam I lb j c₀ F1 F0) ?_ ?_ c
  · intro c hh
    by_cases hc : Inv Δ lam I lb j c₀ c ∧ Valid Δ j c
    swap
    · unfold Xlaw; rw [if_neg hc]; exact le_top
    have hjt : j < c.N 810 := by
      simp only [Cond.holds, decide_eq_true_eq] at hh; rw [hc.1.2.1] at hh; exact hh
    obtain ⟨c₁, hpre, hpq, hq, -, -, -, hlab1, J1, J0, G1, G0, V1, V0, hpost, hharm⟩ :=
      hstep c hc.1 hjt
    obtain ⟨hall, hlaw, -⟩ := hbern I.oracle c₁ hpq hq

    have hJb : ∀ b, b ≤ 1 → 0 ≤ (if b = 1 then J1 else J0) ∧ (if b = 1 then J1 else J0) ≤ 1 := by
      intro b hb
      obtain ⟨c'', -, hinv'', -, -, hJ, -⟩ := hpost _ (BernP_set c₁ b hb) (lab_setN lb c₁ _ _ hlab1)
      have := Jv_mem Δ lam I hs hI lb j c₀ c'' hinv''
      rw [hJ] at this; simpa [setN] using this
    have hJ1 := hJb 1 le_rfl
    have hJ0 := hJb 0 (by norm_num)
    simp only [if_true] at hJ1
    simp only [show (0 : ℕ) ≠ 1 by norm_num, if_false] at hJ0
    obtain ⟨hv1, hv0, hJ, -⟩ := hharm hc.2
    unfold fcBody
    rw [Ep_dexec_seq hpre]
    refine (call_le (P := fun c' => BernP c₁ c' ∧ LabOK lb c') (bs := [bBern])
      (outs := [blk bBern 2]) (lo := 0)
      (out := 402) (by norm_num [blk, bBern])
      (fun n => AllDone_and (hall n) (lab_alldone hO bern n c₁ hlab1)) (fun F hF => hlaw 0 F hF)
      (A1 := if V1 then ENNReal.ofReal J1 * F1 + ENNReal.ofReal (1 - J1) * F0 else ⊤)
      (A0 := if V0 then ENNReal.ofReal J0 * F1 + ENNReal.ofReal (1 - J0) * F0 else ⊤) ?_).trans ?_
    · intro c' hc'
      obtain ⟨c'', hdex, hinv'', -, -, hJ'', -, hV''⟩ := hpost c' hc'.1 hc'.2
      rw [DExec.Ep_eq hdex]
      show Xlaw Δ lam I lb j c₀ F1 F0 (c''.charge 1 1) ≤ _
      rw [Xlaw_charge]
      unfold Xlaw
      by_cases hb1 : c'.N 402 = 1
      · rw [if_pos hb1]; rw [if_pos hb1] at hJ'' hV''
        by_cases hv : V1
        · rw [if_pos ⟨hinv'', hV''.2 hv⟩, if_pos hv, hJ'']
        · rw [if_neg hv]; exact le_top
      · rw [if_neg hb1]; rw [if_neg hb1] at hJ'' hV''
        by_cases hv : V0
        · rw [if_pos ⟨hinv'', hV''.2 hv⟩, if_pos hv, hJ'']
        · rw [if_neg hv]; exact le_top
    · unfold Xlaw; rw [if_pos hc]
      exact mix_le _ _ hq hpq J1 J0 _ hJ1 hJ0 V1 V0 hv1 hv0 hJ F1 F0
  · intro c hh
    by_cases hc : Inv Δ lam I lb j c₀ c ∧ Valid Δ j c
    swap
    · unfold Xlaw; rw [if_neg hc]; exact le_top
    obtain ⟨⟨hN, hLA, hres, hmem, -⟩, h800, hjt, h811, -⟩ := hc.1
    have htj : c.N 810 ≤ j := by
      simp only [Cond.holds, decide_eq_false_iff_not] at hh; omega
    have hPi := Pi_empty Δ lam I j c htj
    set cf := exec I.oracle (fun _ => false) noExt (jmpC ((Cond.njlt 800 810).after c))
      (.ncopy 803 811) with hcf
    have hcfN : cf.N = Function.update c.N 803 (c.N 811) := by
      simp [hcf, exec, jmpC, Cond.after, Config.charge, Config.next]
    have hf' : f cf = f (setN c₀ 803 (c.N 811)) := by
      apply hf
      refine ⟨fun i hi => ?_, fun i hi => ?_, fun a ha => ?_⟩
      · rw [hcfN]
        by_cases h803 : i = 803
        · subst h803; simp [setN]
        · rw [Function.update_of_ne h803]
          simp only [setN, Function.update_of_ne h803]
          rcases hi with hi | hi
          · exact hN i hi
          · simp at hi; exact absurd hi h803
      · have : cf.L = c.L ∧ cf.A = c.A := by
          simp [hcf, exec, jmpC, Cond.after, Config.charge, Config.next]
        rw [this.1, this.2]; exact hLA i hi
      · have : cf.Lm = c.Lm ∧ cf.Nm = c.Nm ∧ cf.Am = c.Am := by
          simp [hcf, exec, jmpC, Cond.after, Config.charge, Config.next]
        rw [this.1, this.2.1, this.2.2]
        obtain ⟨a1, a2, a3⟩ := hmem a ha
        exact ⟨a1, a2, a3⟩
    rw [hf']
    unfold Xlaw; rw [if_pos hc]
    unfold Jv; rw [hPi]
    interval_cases h : c.N 811 <;> simp [sgn, F1, F0]

end Law

end FAC
end HCLS

namespace HCLS
namespace FAC
open HardCoreLocalSampling.Local Finset

section Leaves
variable (Δ : ℕ) (lam : ℚ) (I : LocalInstance)
  (κ Ψ : ℕ → ℝ) (lb j : ℕ) (c₀ : Config) (node bern : Stmt) (Qb : ℕ) (Kw Kb : ℕ → ℕ)

theorem fac_alldone_loop (hO : OracleOK I.oracle Δ lb) (hb : BernSpec bern)
    (hstep : ∀ c, Inv Δ lam I lb j c₀ c → j < c.N 810 → StepOK Δ lam I κ Ψ lb j c₀ node Qb Kw Kb c) :
    ∀ n c, Inv Δ lam I lb j c₀ c →
      AllDone (fun x => Inv Δ lam I lb j c₀ x ∧ x.N 810 ≤ j)
        (sem I.oracle noExt (.loop (.njlt 800 810) (fcBody node bern)) n c) := by
  obtain ⟨-, Cb, -, hbern⟩ := hb
  refine AllDone_loop (Inv Δ lam I lb j c₀) _ (.njlt 800 810) (fcBody node bern) ?_ ?_
  · intro c hc hh m
    have hjt : j < c.N 810 := by
      simp only [Cond.holds, decide_eq_true_eq] at hh; rw [hc.2.1] at hh; exact hh
    obtain ⟨c₁, hpre, hpq, hq, -, -, -, hlab1, J1, J0, G1, G0, V1, V0, hpost, -⟩ := hstep c hc hjt
    obtain ⟨hall, -, -⟩ := hbern I.oracle c₁ hpq hq
    unfold fcBody
    refine AllDone_seq (fun x => x = c₁) _ _ _ m _ (AllDone_of_DExec hpre m) ?_
    intro c1 hc1; subst hc1
    refine AllDone_seq (fun c' => BernP c1 c' ∧ LabOK lb c') _ _ _ m _
      (AllDone_and (hall m) (lab_alldone hO bern m c1 hlab1)) ?_
    intro c' hc'
    obtain ⟨c'', hdex, hinv'', -⟩ := hpost c' hc'.1 hc'.2
    exact AllDone_imp (AllDone_of_DExec hdex m) (fun x hx => by subst hx; exact hinv'')
  · intro c hc hh
    simp only [Cond.holds, decide_eq_false_iff_not] at hh
    exact ⟨hc, by show c.N 810 ≤ j; rw [hc.2.1] at hh; omega⟩

end Leaves

theorem cost_mix (p q : ℕ) (hq : 0 < q) (hpq : p ≤ q) (F1 F0 Φ κ0 μ sl : ℝ) (hF1 : 0 ≤ F1)
    (hF0 : 0 ≤ F0) (hμ : 0 ≤ μ) (hsl : 0 ≤ sl) (V1 V0 : Prop) [Decidable V1] [Decidable V0]
    (hV1 : 0 < p → V1) (hV0 : p < q → V0)
    (hΦ : κ0 + (p : ℝ) / q * F1 + (1 - (p : ℝ) / q) * F0 ≤ Φ) (K : ℕ) (hK : (K : ℝ) ≤ μ * κ0) :
    (K : ENNReal) + ((p : ENNReal) / q * (if V1 then ENNReal.ofReal (μ * F1 + sl) else ⊤) +
      ((q - p : ℕ) : ENNReal) / q * (if V0 then ENNReal.ofReal (μ * F0 + sl) else ⊤)) ≤
      ENNReal.ofReal (μ * Φ + sl) := by
  have e1 : (p : ENNReal) / q * (if V1 then ENNReal.ofReal (μ * F1 + sl) else ⊤) =
      (p : ENNReal) / q * ENNReal.ofReal (μ * F1 + sl) := by
    by_cases hp : p = 0
    · subst hp; simp
    · rw [if_pos (hV1 (by omega))]
  have e0 : ((q - p : ℕ) : ENNReal) / q * (if V0 then ENNReal.ofReal (μ * F0 + sl) else ⊤) =
      ((q - p : ℕ) : ENNReal) / q * ENNReal.ofReal (μ * F0 + sl) := by
    by_cases hp : q - p = 0
    · rw [hp]; simp
    · rw [if_pos (hV0 (by omega))]
  have hw0 : 0 ≤ (p : ℝ) / q := by positivity
  have hw1 : (p : ℝ) / q ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hq)]; exact_mod_cast hpq
  rw [e1, e0, div_ofReal p q hq, sub_div_ofReal p q hq hpq, ← ENNReal.ofReal_mul hw0,
    ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (by positivity)
      (mul_nonneg (by linarith) (by positivity)),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_add (by positivity) (by
      apply add_nonneg (by positivity); exact mul_nonneg (by linarith) (by positivity))]
  apply ENNReal.ofReal_le_ofReal
  have : μ * ((p : ℝ) / q * F1 + (1 - (p : ℝ) / q) * F0) ≤ μ * (Φ - κ0) :=
    mul_le_mul_of_nonneg_left (by linarith) hμ
  nlinarith

section Cost
variable (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (hs : Standing Δ lam) (hI : ValidInput I Δ)
  (κ Ψ : ℕ → ℝ) (hκ0 : ∀ f, 0 ≤ κ f) (hΨ0 : ∀ f, 0 ≤ Ψ f) (lb j : ℕ) (c₀ : Config)
  (node bern : Stmt) (Qb : ℕ) (Kw Kb : ℕ → ℕ)

open Classical in

noncomputable def Xcost (acc : Config → ℕ) (μ sl : ℝ) (c : Config) : ENNReal :=
  if Inv Δ lam I lb j c₀ c ∧ Valid Δ j c then
    (acc c : ENNReal) + ENNReal.ofReal (μ * Phi Δ lam κ Ψ j c + sl)
  else ⊤

include hs hI hκ0 hΨ0 in
theorem fac_cost_loop (hb : BernSpec bern)
    (hstep : ∀ c, Inv Δ lam I lb j c₀ c → j < c.N 810 → StepOK Δ lam I κ Ψ lb j c₀ node Qb Kw Kb c)
    (acc : Config → ℕ) (hacc : acc = Config.word ∨ acc = Config.bit) (Ka : ℕ → ℕ)
    (hKa : ∀ (x y : Config) (t : ℕ), x.word ≤ y.word + Kw t → x.bit ≤ y.bit + Kb t →
      acc x ≤ acc y + Ka t)
    (hjmp : ∀ x : Config, acc (jmpC x) = acc x + 1)
    (μ sl : ℝ) (hμ : 0 ≤ μ) (hsl : 0 ≤ sl)
    (Cb : ℕ → ℕ) (hCb : ∀ (c : Config), c.N (blk bBern 0) ≤ c.N (blk bBern 1) →
      0 < c.N (blk bBern 1) → CostBound I.oracle bern c (Cb (c.N (blk bBern 1)))
        (Cb (c.N (blk bBern 1))))
    (hCbm : Monotone Cb)
    (hK : ∀ t, ((Ka t + Cb Qb + Ka t + 1 : ℕ) : ℝ) ≤ μ * κ (t - 1))
    (hbAll : ∀ (c : Config), LabOK lb c → c.N (blk bBern 0) ≤ c.N (blk bBern 1) →
      0 < c.N (blk bBern 1) →
      ∀ n, AllDone (fun c' => BernP c c' ∧ LabOK lb c') (sem I.oracle noExt bern n c))
    (hbLaw : ∀ (c : Config), c.N (blk bBern 0) ≤ c.N (blk bBern 1) → 0 < c.N (blk bBern 1) →
      ∀ (lo : ℕ) (f : Config → ENNReal), Insens [bBern] [blk bBern 2] lo f →
        Ep I.oracle noExt bern f c ≤
          (c.N (blk bBern 0) : ENNReal) / (c.N (blk bBern 1) : ENNReal) *
              f (setN c (blk bBern 2) 1) +
            ((c.N (blk bBern 1) - c.N (blk bBern 0) : ℕ) : ENNReal) / (c.N (blk bBern 1) : ENNReal) *
              f (setN c (blk bBern 2) 0))
    (fexit : Config → ENNReal)
    (hexit : ∀ c, Inv Δ lam I lb j c₀ c → c.N 810 ≤ j →
      fexit (jmpC ((Cond.njlt 800 810).after c)) ≤ (acc c : ENNReal) + ENNReal.ofReal sl) :
    ∀ n c, E I.oracle noExt (.loop (.njlt 800 810) (fcBody node bern)) n fexit
      (fun x => (acc x : ENNReal)) c ≤ Xcost Δ lam I κ Ψ lb j c₀ acc μ sl c := by
  classical
  have hXge : ∀ x, (acc x : ENNReal) ≤ Xcost Δ lam I κ Ψ lb j c₀ acc μ sl x := by
    intro x; unfold Xcost; split_ifs
    · exact le_self_add
    · exact le_top
  have hXj : ∀ x, Xcost Δ lam I κ Ψ lb j c₀ acc μ sl (jmpC x) =
      if Inv Δ lam I lb j c₀ x ∧ Valid Δ j x then
        ((acc x + 1 : ℕ) : ENNReal) + ENNReal.ofReal (μ * Phi Δ lam κ Ψ j x + sl) else ⊤ := by
    intro x; unfold Xcost; rw [hjmp]; rfl
  refine E_loop_park (.njlt 800 810) (fcBody node bern) _ _ _ hXge ?_ ?_
  · intro c hh m
    by_cases hc : Inv Δ lam I lb j c₀ c ∧ Valid Δ j c
    swap
    · unfold Xcost; rw [if_neg hc]; exact le_top
    have hjt : j < c.N 810 := by
      simp only [Cond.holds, decide_eq_true_eq] at hh; rw [hc.1.2.1] at hh; exact hh
    obtain ⟨c₁, hpre, hpq, hq, hqb, hw1, hb1, hlab1, J1, J0, G1, G0, V1, V0, hpost, hharm⟩ :=
      hstep c hc.1 hjt
    obtain ⟨-, -, -, hF⟩ := hharm hc.2
    obtain ⟨hv1, hv0, -, -⟩ := hharm hc.2
    set t := c.N 810

    have hGb : ∀ b, b ≤ 1 → 0 ≤ (if b = 1 then G1 else G0) := by
      intro b hb
      obtain ⟨c'', -, hinv'', -, -, -, hG, -⟩ := hpost _ (BernP_set c₁ b hb) (lab_setN lb c₁ _ _ hlab1)
      have := Phi_nonneg Δ lam I hs hI κ Ψ hκ0 hΨ0 lb j c₀ c'' hinv''
      rw [hG] at this; simpa [setN] using this
    have hG1 := hGb 1 le_rfl
    have hG0 := hGb 0 (by norm_num)
    simp only [if_true] at hG1
    simp only [show (0 : ℕ) ≠ 1 by norm_num, if_false] at hG0
    set F := fun x => Xcost Δ lam I κ Ψ lb j c₀ acc μ sl (jmpC x) with hFdef
    have hFge : ∀ x, (acc x : ENNReal) ≤ F x := fun x => by
      simp only [hFdef]; refine le_trans ?_ (hXge _); rw [hjmp]; exact_mod_cast Nat.le_succ _
    set A1 : ENNReal := if V1 then ENNReal.ofReal (μ * G1 + sl) else ⊤ with hA1
    set A0 : ENNReal := if V0 then ENNReal.ofReal (μ * G0 + sl) else ⊤ with hA0
    set H : Config → ENNReal := fun c' => ((Ka t + 1 : ℕ) : ENNReal) +
      (if c'.N 402 = 1 then A1 else A0) with hHdef
    unfold fcBody
    calc E I.oracle noExt (.seq (fcPre node) (.seq bern fcPost)) m F (fun x => (acc x : ENNReal))
          ((Cond.njlt 800 810).after c)
        ≤ E I.oracle noExt (.seq bern fcPost) m F (fun x => (acc x : ENNReal)) c₁ := by
          apply E_dexec_seq hpre
          intro x hx1 hx2
          refine le_trans ?_ (E_acc_ge _ m c₁ acc hacc _ _ hFge (fun _ => le_rfl))
          rcases hacc with rfl | rfl
          · exact_mod_cast hx1
          · exact_mod_cast hx2
      _ = E I.oracle noExt bern m (fun c' => E I.oracle noExt fcPost m F
            (fun x => (acc x : ENNReal)) c') (fun x => (acc x : ENNReal)) c₁ := E_seq _ _ _ _ _ _
      _ ≤ E I.oracle noExt bern m (fun c' => (acc c' : ENNReal) + H c')
            (fun x => (acc x : ENNReal)) c₁ := by
          apply E_mono_all bern m c₁ (hbAll c₁ hlab1 hpq hq m) _ (fun _ => le_rfl)
          intro c' hc'
          obtain ⟨c'', hdex, hinv'', hw2, hb2, -, hG'', hV''⟩ := hpost c' hc'.1 hc'.2
          have hcost : acc c'' ≤ acc c' + Ka t := hKa c'' c' t hw2 hb2
          refine (DExec.E_le hdex m _ _ (fun x hx1 hx2 => ?_)).trans ?_
          · refine le_trans ?_ (hFge c'')
            rcases hacc with rfl | rfl
            · exact_mod_cast hx1
            · exact_mod_cast hx2
          · simp only [hFdef, hHdef]
            rw [hXj]
            by_cases hb1' : c'.N 402 = 1
            · rw [if_pos hb1']; rw [if_pos hb1'] at hG'' hV''
              by_cases hv : V1
              · rw [if_pos ⟨hinv'', hV''.2 hv⟩, hA1, if_pos hv, hG'', ← add_assoc]
                gcongr
                exact_mod_cast (by omega : acc c'' + 1 ≤ acc c' + (Ka t + 1))
              · rw [hA1, if_neg hv]; simp
            · rw [if_neg hb1']; rw [if_neg hb1'] at hG'' hV''
              by_cases hv : V0
              · rw [if_pos ⟨hinv'', hV''.2 hv⟩, hA0, if_pos hv, hG'', ← add_assoc]
                gcongr
                exact_mod_cast (by omega : acc c'' + 1 ≤ acc c' + (Ka t + 1))
              · rw [hA0, if_neg hv]; simp
      _ ≤ E I.oracle noExt bern m (fun x => (acc x : ENNReal)) (fun x => (acc x : ENNReal)) c₁ +
            Ep I.oracle noExt bern H c₁ := E_split bern m c₁ acc H
      _ ≤ ((acc c₁ + Cb Qb : ℕ) : ENNReal) +
            (((Ka t + 1 : ℕ) : ENNReal) + ((c₁.N 400 : ENNReal) / (c₁.N 401 : ENNReal) * A1 +
              ((c₁.N 401 - c₁.N 400 : ℕ) : ENNReal) / (c₁.N 401 : ENNReal) * A0)) := by
          gcongr
          · have hcb := hCb c₁ hpq hq m
            have hmono : Cb (c₁.N (blk bBern 1)) ≤ Cb Qb := hCbm hqb
            rcases hacc with rfl | rfl
            · refine hcb.1.trans ?_; exact_mod_cast (by omega)
            · refine hcb.2.trans ?_; exact_mod_cast (by omega)
          · refine (hbLaw c₁ hpq hq 0 H ?_).trans (le_of_eq ?_)
            · intro x y hxy
              simp only [hHdef]
              rw [hxy.1 402 (Or.inr (by norm_num [blk, bBern]))]
            · have h1 : Function.update c₁.N (blk bBern 2) 1 402 = 1 := by simp [blk, bBern]
              have h0 : Function.update c₁.N (blk bBern 2) 0 402 = 0 := by simp [blk, bBern]
              simp only [hHdef, setN, h1, h0, if_true, zero_ne_one, if_false]
              have hsum : (c₁.N 400 : ENNReal) / (c₁.N 401 : ENNReal) +
                  ((c₁.N 401 - c₁.N 400 : ℕ) : ENNReal) / (c₁.N 401 : ENNReal) = 1 := by
                rw [ENNReal.div_add_div_same, ← Nat.cast_add, Nat.add_sub_cancel' hpq,
                  ENNReal.div_self (by exact_mod_cast hq.ne') (by simp)]
              calc _ = ((c₁.N 400 : ENNReal) / (c₁.N 401 : ENNReal) +
                    ((c₁.N 401 - c₁.N 400 : ℕ) : ENNReal) / (c₁.N 401 : ENNReal)) *
                      ((Ka t + 1 : ℕ) : ENNReal) +
                    ((c₁.N 400 : ENNReal) / (c₁.N 401 : ENNReal) * A1 +
                      ((c₁.N 401 - c₁.N 400 : ℕ) : ENNReal) / (c₁.N 401 : ENNReal) * A0) := by
                    simp only [blk, bBern]; ring
                _ = _ := by rw [hsum, one_mul]
      _ ≤ Xcost Δ lam I κ Ψ lb j c₀ acc μ sl c := by
          unfold Xcost; rw [if_pos hc]
          have hc1 : acc c₁ ≤ acc c + Ka t := hKa c₁ c t hw1 hb1
          have hmix := cost_mix _ _ hq hpq G1 G0 (Phi Δ lam κ Ψ j c) (κ (t - 1)) μ sl hG1 hG0 hμ hsl
            V1 V0 hv1 hv0 hF (Ka t + Cb Qb + Ka t + 1) (hK t)
          calc ((acc c₁ + Cb Qb : ℕ) : ENNReal) + (((Ka t + 1 : ℕ) : ENNReal) +
                ((c₁.N 400 : ENNReal) / (c₁.N 401 : ENNReal) * A1 +
                  ((c₁.N 401 - c₁.N 400 : ℕ) : ENNReal) / (c₁.N 401 : ENNReal) * A0))
              ≤ (acc c : ENNReal) + (((Ka t + Cb Qb + Ka t + 1 : ℕ) : ENNReal) +
                ((c₁.N 400 : ENNReal) / (c₁.N 401 : ENNReal) * A1 +
                  ((c₁.N 401 - c₁.N 400 : ℕ) : ENNReal) / (c₁.N 401 : ENNReal) * A0)) := by
                have hle : ((acc c₁ + Cb Qb : ℕ) : ENNReal) + ((Ka t + 1 : ℕ) : ENNReal) ≤
                    (acc c : ENNReal) + ((Ka t + Cb Qb + Ka t + 1 : ℕ) : ENNReal) := by
                  rw [← Nat.cast_add, ← Nat.cast_add]; exact_mod_cast (by omega)
                simpa only [add_assoc] using add_le_add hle (le_refl
                  ((c₁.N 400 : ENNReal) / (c₁.N 401 : ENNReal) * A1 +
                    ((c₁.N 401 - c₁.N 400 : ℕ) : ENNReal) / (c₁.N 401 : ENNReal) * A0))
            _ ≤ _ := by rw [← hA1, ← hA0] at hmix; exact add_le_add le_rfl hmix
  · intro c hh
    by_cases hc : Inv Δ lam I lb j c₀ c ∧ Valid Δ j c
    swap
    · unfold Xcost; rw [if_neg hc]; exact le_top
    have htj : c.N 810 ≤ j := by
      simp only [Cond.holds, decide_eq_false_iff_not] at hh; rw [hc.1.2.1] at hh; omega
    refine (hexit c hc.1 htj).trans ?_
    unfold Xcost; rw [if_pos hc]
    gcongr
    have := Phi_nonneg Δ lam I hs hI κ Ψ hκ0 hΨ0 lb j c₀ c hc.1
    nlinarith

end Cost

end FAC
end HCLS

end

section
namespace HCLS
namespace FAC
open HardCoreLocalSampling.Local Finset

section Gen
variable (O : Oracle)

def OpsAll (V lb : ℕ) : Config → List Instr → Prop
  | _, [] => True
  | c, i :: l => OpsLe V lb c i ∧ OpsAll V lb (exec O (fun _ => false) noExt c i) l

def CLe (n V lb : ℕ) (x y : Config) : Prop :=
  y.word ≤ x.word + n * Ch V ∧ y.bit ≤ x.bit + n * (Ch V + lb)

variable {O}

theorem CLe_trans {n m V lb : ℕ} {x y z : Config} (h1 : CLe n V lb x y) (h2 : CLe m V lb y z) :
    CLe (n + m) V lb x z := by
  unfold CLe at *; rw [Nat.add_mul, Nat.add_mul]; omega

theorem CLe_mono {n m V lb : ℕ} {x y : Config} (h : CLe n V lb x y) (hnm : n ≤ m) :
    CLe m V lb x y := by
  unfold CLe at *
  have := Nat.mul_le_mul_right (Ch V) hnm
  have := Nat.mul_le_mul_right (Ch V + lb) hnm
  omega

theorem CLe_refl (V lb : ℕ) (x : Config) : CLe 0 V lb x x := by unfold CLe; simp

theorem Ch_ge (V : ℕ) : 1 + 2 * Nat.size V ≤ Ch V := by
  unfold Ch; nlinarith

theorem CLe_fold (V lb : ℕ) (l : List Instr) (c : Config) (h : OpsAll O V lb c l) :
    CLe l.length V lb c (l.foldl (exec O (fun _ => false) noExt) c) := by
  induction l generalizing c with
  | nil => exact CLe_refl V lb c
  | cons i l ih =>
    have h0 := exec_cost (O := O) (ω := fun _ => false) (ξ := noExt) V lb c i h.1
    have h1 := ih _ h.2
    simp only [List.foldl_cons, List.length_cons]
    have : CLe 1 V lb c (exec O (fun _ => false) noExt c i) := by
      unfold CLe; omega
    have := CLe_trans this h1
    rwa [Nat.add_comm] at this

theorem CLe_jmp (V lb : ℕ) (x : Config) : CLe 1 V lb x (jmpC x) := by
  have := Ch_ge V
  unfold CLe; simp only [jmpC, Config.charge]; omega

theorem CLe_charge (V lb : ℕ) (x : Config) (w b : ℕ) (hw : w ≤ Ch V) (hb : b ≤ Ch V) :
    CLe 1 V lb x (x.charge w b) := by
  unfold CLe; simp only [Config.charge]; omega

theorem CLe_njz (V lb r : ℕ) (x : Config) (h : x.N r ≤ V) :
    CLe 1 V lb x ((Cond.njz r).after x) := by
  have := Ch_ge V; have := Nat.size_le_size h
  exact CLe_charge V lb x _ _ (by simp only [Cond.cw, sz]; omega) (by simp only [Cond.cb, sz]; omega)

theorem CLe_njlt (V lb r s : ℕ) (x : Config) (h1 : x.N r ≤ V) (h2 : x.N s ≤ V) :
    CLe 1 V lb x ((Cond.njlt r s).after x) := by
  have := Ch_ge V; have := Nat.size_le_size h1; have := Nat.size_le_size h2
  exact CLe_charge V lb x _ _ (by simp only [Cond.cw, sz]; omega) (by simp only [Cond.cb, sz]; omega)

def ch4 (S0 S1 S2 S3 : Stmt) : Stmt :=
  .ite (.njz 813) S0 (.ite (.njlt 813 850) S1 (.ite (.njlt 813 851) S2 S3))

theorem fcPre_eq (node : Stmt) :
    fcPre node = .seq (fSeq fcBase) (ch4 (fcFreshPre node) fcStage2Pre fcFairPre fcSampPre) := rfl

theorem fcPost_eq : fcPost = ch4 fcFreshPost fcStage2Post fcFairPost fcSampPost := rfl

def pk1 (x : Config) : Config := (Cond.njlt 813 850).after ((Cond.njz 813).after x)
def pk2 (x : Config) : Config := (Cond.njlt 813 851).after (pk1 x)

theorem pk1_regs (x : Config) : (pk1 x).N = x.N ∧ (pk1 x).L = x.L ∧ (pk1 x).A = x.A ∧
    (pk1 x).Nm = x.Nm ∧ (pk1 x).Lm = x.Lm ∧ (pk1 x).Am = x.Am ∧ (pk1 x).result = x.result := by
  simp [pk1, Cond.after, Config.charge]

theorem pk2_regs (x : Config) : (pk2 x).N = x.N ∧ (pk2 x).L = x.L ∧ (pk2 x).A = x.A ∧
    (pk2 x).Nm = x.Nm ∧ (pk2 x).Lm = x.Lm ∧ (pk2 x).Am = x.Am ∧ (pk2 x).result = x.result := by
  simp [pk2, pk1, Cond.after, Config.charge]

variable {S0 S1 S2 S3 : Stmt}

theorem ch4_0 (x : Config) (h : x.N 813 = 0) {y : Config}
    (hd : DExec O noExt S0 ((Cond.njz 813).after x) y) : DExec O noExt (ch4 S0 S1 S2 S3) x y :=
  DExec.iteT _ _ _ _ _ (by simp [Cond.holds, h]) hd

theorem ch4_1 (x : Config) (h : x.N 813 = 1) (h850 : x.N 850 = 2) {y : Config}
    (hd : DExec O noExt S1 (pk1 x) y) : DExec O noExt (ch4 S0 S1 S2 S3) x (jmpC y) :=
  DExec.iteF _ _ _ _ _ (by simp [Cond.holds, h])
    (DExec.iteT _ _ _ _ _ (by simp [Cond.holds, Cond.after, Config.charge, h, h850]) hd)

theorem ch4_2 (x : Config) (h : x.N 813 = 2) (h850 : x.N 850 = 2) (h851 : x.N 851 = 3)
    {y : Config} (hd : DExec O noExt S2 (pk2 x) y) :
    DExec O noExt (ch4 S0 S1 S2 S3) x (jmpC (jmpC y)) :=
  DExec.iteF _ _ _ _ _ (by simp [Cond.holds, h])
    (DExec.iteF _ _ _ _ _ (by simp [Cond.holds, Cond.after, Config.charge, h, h850])
      (DExec.iteT _ _ _ _ _ (by simp [pk1, Cond.holds, Cond.after, Config.charge, h, h851]) hd))

theorem ch4_3 (x : Config) (h : x.N 813 = 3) (h850 : x.N 850 = 2) (h851 : x.N 851 = 3)
    {y : Config} (hd : DExec O noExt S3 (pk2 x) y) :
    DExec O noExt (ch4 S0 S1 S2 S3) x (jmpC (jmpC (jmpC y))) :=
  DExec.iteF _ _ _ _ _ (by simp [Cond.holds, h])
    (DExec.iteF _ _ _ _ _ (by simp [Cond.holds, Cond.after, Config.charge, h, h850])
      (DExec.iteF _ _ _ _ _ (by simp [pk1, Cond.holds, Cond.after, Config.charge, h, h851]) hd))

theorem CLe_pk0 (V lb : ℕ) (x : Config) (h : x.N 813 ≤ V) :
    CLe 1 V lb x ((Cond.njz 813).after x) := CLe_njz V lb 813 x h

theorem CLe_pk1 (V lb : ℕ) (x : Config) (h : x.N 813 ≤ V) (h1 : x.N 850 ≤ V) :
    CLe 2 V lb x (pk1 x) :=
  CLe_trans (CLe_njz V lb 813 x h)
    (CLe_njlt V lb 813 850 _ (by simpa [Cond.after, Config.charge] using h)
      (by simpa [Cond.after, Config.charge] using h1))

theorem CLe_pk2 (V lb : ℕ) (x : Config) (h : x.N 813 ≤ V) (h1 : x.N 850 ≤ V)
    (h2 : x.N 851 ≤ V) : CLe 3 V lb x (pk2 x) :=
  CLe_trans (CLe_pk1 V lb x h h1)
    (CLe_njlt V lb 813 851 _ (by rw [(pk1_regs x).1]; exact h) (by rw [(pk1_regs x).1]; exact h2))

def WRi (bs : List ℕ) (i : Instr) : Bool :=
  gl i && (wN i ++ wL i ++ wA i).all (fun r => decide (r / 100 ∈ bs))

def WR (bs : List ℕ) : Stmt → Bool
  | .skip => true
  | .ins i => WRi bs i
  | .seq s t => WR bs s && WR bs t
  | .ite _ s t => WR bs s && WR bs t
  | .loop _ s => WR bs s
  | .nbr .. => false

theorem rf_refl (bs : List ℕ) (x : Config) : RegFrame bs [] x x :=
  ⟨fun _ _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, rfl⟩

theorem rf_trans {bs : List ℕ} {x y z : Config} (h1 : RegFrame bs [] x y)
    (h2 : RegFrame bs [] y z) : RegFrame bs [] x z := by
  refine ⟨fun i hi hg => ?_, fun i hi => ?_, ?_⟩
  · rw [h2.1 i hi hg, h1.1 i hi hg]
  · rw [(h2.2.1 i hi).1, (h1.2.1 i hi).1, (h2.2.1 i hi).2, (h1.2.1 i hi).2]; exact ⟨rfl, rfl⟩
  · rw [h2.2.2, h1.2.2]

theorem rf_mono {bs bs' : List ℕ} {x y : Config} (h : RegFrame bs [] x y)
    (hs : ∀ b ∈ bs, b ∈ bs') : RegFrame bs' [] x y := by
  refine ⟨fun i hi hg => h.1 i (fun h' => hi (hs _ h')) hg, fun i hi => h.2.1 i
    (fun h' => hi (hs _ h')), h.2.2⟩

theorem rf_charge (bs : List ℕ) (x : Config) (w b : ℕ) : RegFrame bs [] x (x.charge w b) :=
  rf_refl bs x

theorem rf_exec (bs : List ℕ) (i : Instr) (hw : WRi bs i = true) (x : Config) :
    RegFrame bs [] x (exec O (fun _ => false) noExt x i) := by
  simp only [WRi, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
  obtain ⟨hg, hw⟩ := hw
  have hf := exec_frame (O := O) (ω := fun _ => false) (ξ := noExt) i hg x
  refine ⟨fun r hr _ => hf.1 r (fun h => hr (hw r (by simp [h]))),
    fun r hr => ⟨hf.2.1 r (fun h => hr (hw r (by simp [h]))),
      hf.2.2.1 r (fun h => hr (hw r (by simp [h])))⟩, hf.2.2.2.1⟩

theorem rf_dexec (bs : List ℕ) {S : Stmt} (hS : WR bs S = true) {x y : Config}
    (h : DExec O noExt S x y) : RegFrame bs [] x y := by
  induction h with
  | skip c => exact rf_refl bs c
  | ins i c hi => exact rf_exec bs i hS c
  | seq s t c c₁ c₂ _ _ ih1 ih2 =>
    simp only [WR, Bool.and_eq_true] at hS
    exact rf_trans (ih1 hS.1) (ih2 hS.2)
  | iteT C s t c c' _ _ ih =>
    simp only [WR, Bool.and_eq_true] at hS
    exact rf_trans (rf_charge bs c _ _) (ih hS.1)
  | iteF C s t c c' _ _ ih =>
    simp only [WR, Bool.and_eq_true] at hS
    exact rf_trans (rf_trans (rf_charge bs c _ _) (ih hS.2)) (rf_charge bs c' 1 1)
  | loopT C s c c₁ c₂ _ _ _ ih1 ih2 =>
    exact rf_trans (rf_trans (rf_charge bs c _ _) (ih1 hS)) (rf_trans (rf_charge bs c₁ 1 1)
      (ih2 hS))
  | loopF C s c _ => exact rf_trans (rf_charge bs c _ _) (rf_charge bs _ 1 1)
  | nbrS => simp [WR] at hS
  | nbrN => simp [WR] at hS

theorem out_of {Δ lb j : ℕ} {c₀ x y : Config} (hx : Out Δ lb j c₀ x) (hrf : RegFrame bsFac [] x y)
    (hm : MemBelow (fb Δ j) x y) (hl : LabOK lb y) : Out Δ lb j c₀ y := by
  obtain ⟨hN, hLA, hres, hmem, -⟩ := hx
  refine ⟨fun i hi => by rw [hrf.1 i hi (by simp), hN i hi], fun i hi => ?_, by rw [hrf.2.2, hres],
    memBelow_trans hmem hm, hl⟩
  rw [(hrf.2.1 i hi).1, (hrf.2.1 i hi).2]; exact hLA i hi

end Gen

end FAC
end HCLS

end

section
namespace HCLS
namespace FAC
open HardCoreLocalSampling.Local Finset

theorem par_of {Δ lb j : ℕ} {lam : ℚ} {c₀ c : Config} (hout : Out Δ lb j c₀ c)
    (hp : ParamsOK Δ lam c₀) : ParamsOK Δ lam c := by
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11⟩ := hp
  have h := hout.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h _ (by decide)]; exact p0
  · rw [h _ (by decide)]; exact p1
  · rw [h _ (by decide)]; exact p2
  · rw [h _ (by decide)]; exact p3
  · rw [h _ (by decide)]; exact p4
  · rw [h _ (by decide)]; exact p5
  · rw [h _ (by decide)]; exact p6
  · rw [h _ (by decide)]; exact p7
  · rw [h _ (by decide)]; exact p8
  · rw [h _ (by decide)]; exact p9
  · rw [h _ (by decide)]; exact p10
  · rw [h _ (by decide)]; exact p11

section Shared
variable (O : Oracle)

theorem base_facts (c : Config) (V lb : ℕ) (h14 : c.N 14 = 1) (h800 : c.N 800 ≤ V)
    (h810 : c.N 810 ≤ V) (h9 : c.N 9 ≤ V) (h1 : 1 ≤ V) :
    let cb := fcBase.foldl (exec O (fun _ => false) noExt) ((Cond.njlt 800 810).after c)
    cb.N 840 = c.N 810 - 1 ∧ cb.N 812 = c.N 9 * (c.N 810 - 1) ∧
    (∀ r, r ≠ 840 → r ≠ 812 → cb.N r = c.N r) ∧ cb.L = c.L ∧ cb.A = c.A ∧ cb.Nm = c.Nm ∧
    cb.Lm = c.Lm ∧ cb.Am = c.Am ∧ cb.result = c.result ∧ CLe 3 V lb c cb := by
  intro cb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (simp [cb, fcBase, exec, Config.next, Config.charge, Cond.after,
    Function.update_apply, h14]; done)
  · intro r h1 h2
    simp [cb, fcBase, exec, Config.next, Config.charge, Cond.after, Function.update_apply, h1, h2]
  · have := CLe_trans (CLe_njlt V lb 800 810 c h800 h810)
      (CLe_fold (O := O) V lb fcBase _ (by
        simp [OpsAll, OpsLe, fcBase, exec, Config.next, Config.charge, Cond.after,
          Function.update_apply, h14]
        omega))
    exact this

theorem pop_post (y : Config) (V lb : ℕ) (h810 : y.N 810 ≤ V) (h14 : y.N 14 = 1)
    (h812 : y.N 812 + 1 ≤ V) (h9 : y.N 9 ≤ V) (hm : y.Nm (y.N 812 - y.N 9 + 1) ≤ V) (h3 : 3 ≤ V) :
    let z := fcPop.foldl (exec O (fun _ => false) noExt) y
    z.N 810 = y.N 810 - 1 ∧ z.N 813 = 3 ∧ z.N 815 = 1 ∧
    z.N 814 = y.Nm (y.N 812 - y.N 9 + 1) - 1 ∧
    (∀ r, r ≠ 810 → r ≠ 813 → r ≠ 815 → r ≠ 859 → r ≠ 844 → r ≠ 860 → r ≠ 861 → r ≠ 814 →
      z.N r = y.N r) ∧
    z.Nm = y.Nm ∧ z.Lm = y.Lm ∧ z.Am = y.Am ∧ z.L = y.L ∧ z.result = y.result ∧
    CLe 9 V lb y z := by
  intro z
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (simp [z, fcPop, exec, Config.next, Config.charge, Function.update_apply, h14]; done)
  · intro r h1 h2 h3 h4 h5 h6 h7 h8
    simp [z, fcPop, exec, Config.next, Config.charge, Function.update_apply, h1, h2, h3, h4, h5, h6,
      h7, h8]
  · apply CLe_fold
    simp [OpsAll, OpsLe, fcPop, exec, Config.next, Config.charge, Function.update_apply, h14]
    omega

theorem bern_facts {c₁ c' : Config} (h : BernP c₁ c') :
    (∀ r, r / 100 ≠ 4 → c'.N r = c₁.N r) ∧ (∀ r, r / 100 ≠ 4 → c'.L r = c₁.L r ∧ c'.A r = c₁.A r) ∧
    c'.Lm = c₁.Lm ∧ c'.Nm = c₁.Nm ∧ c'.Am = c₁.Am ∧ c'.result = c₁.result ∧ c'.N 402 ≤ 1 := by
  obtain ⟨⟨hN, hLA, hres⟩, ⟨hL, hNm, hA⟩, h402⟩ := h
  exact ⟨fun r hr => hN r (by simpa using hr) (by simp), fun r hr => hLA r (by simpa using hr),
    hL, hNm, hA, hres, h402⟩

end Shared

theorem fsz_ge (Δ : ℕ) : 8 ≤ fsz Δ := by unfold fsz; omega

theorem addr_pop (Δ t : ℕ) : fsz Δ * (t - 1) - fsz Δ + 1 = fb Δ (t - 2) + 1 := by
  unfold fb
  have := Nat.mul_sub_one (fsz Δ) (t - 1)
  rw [show t - 2 = t - 1 - 1 by omega, this]

section Cur
variable (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (hs : Standing Δ lam) (hI : ValidInput I Δ)
  (lb j : ℕ) (c₀ : Config) (hcur0 : ∀ f < j, frCur Δ c₀ f ≤ Δ + 1)

include hs hI hcur0 in

theorem pop_cur (c : Config) (hout : Out Δ lb j c₀ c) (hst : StackOK Δ lam I j c)
    (hjt : j < c.N 810) (htop : frCur Δ c (c.N 810 - 1) ≤ Δ + 1) :
    c.Nm (fsz Δ * (c.N 810 - 1) - fsz Δ + 1) ≤ Δ + 1 := by
  rw [addr_pop]
  by_cases h2 : 2 ≤ c.N 810
  · exact curB Δ lam I hs hI lb j c₀ hcur0 c hout hst _ (by omega)
  · have e : c.N 810 - 2 = c.N 810 - 1 := by omega
    rw [e]; exact htop

end Cur

section Fair
variable (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (hs : Standing Δ lam) (hI : ValidInput I Δ)
  (κ Ψ : ℕ → ℝ) (lb j : ℕ) (c₀ : Config) (hcur0 : ∀ f < j, frCur Δ c₀ f ≤ Δ + 1)
  (hO : OracleOK I.oracle Δ lb) (hP0 : ParamsOK Δ lam c₀) (node : Stmt)

def fairL : List Instr := [.nconst 400 1, .nconst 401 2]

include hs hI hcur0 hO hP0 in
theorem step_fair (c : Config) (hinv : Inv Δ lam I lb j c₀ c) (hjt : j < c.N 810)
    (h2 : c.N 813 = 2) (V : ℕ) (hV : fsz Δ * (c.N 810 + 1) + Δ + 4 ≤ V) (Qb : ℕ) (hQb : 2 ≤ Qb)
    (Kw Kb : ℕ → ℕ) (hKw : 100 * Ch V ≤ Kw (c.N 810))
    (hKb : 100 * (Ch V + lb) ≤ Kb (c.N 810)) :
    StepOK Δ lam I κ Ψ lb j c₀ node Qb Kw Kb c := by
  unfold StepOK
  have hinv0 := hinv
  obtain ⟨hout, h800, -, h811, -, h850, h851, hst, htop⟩ := hinv
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hFS⟩ := par_of hout hP0
  have h14 : c.N 14 = 1 := (par_of hout hP0).2.1
  have hFS8 := fsz_ge Δ
  set t := c.N 810 with htdef
  have hVt : t ≤ V := by nlinarith
  have hFt : c.N 9 * (t - 1) + 1 + c.N 9 ≤ V := by
    rw [hFS]; have : fsz Δ * (t - 1) + fsz Δ ≤ fsz Δ * (t + 1) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨b840, b812, bN, bL, bA, bNm, bLm, bAm, bres, bC⟩ :=
    base_facts I.oracle c V lb h14 (by omega) hVt (by rw [hFS]; nlinarith) (by omega)
  set cb := fcBase.foldl (exec I.oracle (fun _ => false) noExt) ((Cond.njlt 800 810).after c)
    with hcb
  set c₁ := jmpC (jmpC (fairL.foldl (exec I.oracle (fun _ => false) noExt) (pk2 cb))) with hc₁
  have hcb813 : cb.N 813 = 2 := by rw [bN 813 (by decide) (by decide)]; exact h2
  have hcb850 : cb.N 850 = 2 := by rw [bN 850 (by decide) (by decide)]; exact h850
  have hcb851 : cb.N 851 = 3 := by rw [bN 851 (by decide) (by decide)]; exact h851
  have hd : ∀ S0, DExec I.oracle noExt (.seq (fSeq fcBase) (ch4 S0 fcStage2Pre fcFairPre fcSampPre))
      ((Cond.njlt 800 810).after c) c₁ := fun S0 =>
    DExec.seq _ _ _ _ _ (fSeq_dexec _ (by simp [fcBase]) _)
      (ch4_2 cb hcb813 hcb850 hcb851 (fSeq_dexec fairL (by simp [fairL]) _))
  have hpre : DExec I.oracle noExt (fcPre node) ((Cond.njlt 800 810).after c) c₁ := by
    rw [fcPre_eq]; exact hd _
  have hrf1 : RegFrame bsFac [] c c₁ :=
    rf_trans (rf_charge bsFac c _ _) (rf_dexec bsFac (by decide) (hd .skip))
  have c1N : ∀ r, r ≠ 400 → r ≠ 401 → c₁.N r = cb.N r := by
    intro r h1 h2
    simp [hc₁, fairL, pk2, pk1, jmpC, exec, Config.next, Config.charge, Cond.after,
      Function.update_apply, h1, h2]
  have c1400 : c₁.N 400 = 1 := by
    simp [hc₁, fairL, pk2, pk1, jmpC, exec, Config.next, Config.charge, Cond.after]
  have c1401 : c₁.N 401 = 2 := by
    simp [hc₁, fairL, pk2, pk1, jmpC, exec, Config.next, Config.charge, Cond.after]
  have c1mem : c₁.Lm = c.Lm ∧ c₁.Nm = c.Nm ∧ c₁.Am = c.Am ∧ c₁.L = c.L := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [hc₁, fairL, pk2, pk1, jmpC, exec, Config.next, Config.charge, Cond.after, bLm, bNm, bAm,
      bL]
  have c1C : CLe 10 V lb c c₁ := by
    have e1 := CLe_pk2 V lb cb (by omega) (by omega) (by omega)
    have e2 := CLe_fold (O := I.oracle) V lb fairL (pk2 cb) (by
      simp [OpsAll, OpsLe, fairL]; omega)
    have e3 := CLe_jmp V lb (fairL.foldl (exec I.oracle (fun _ => false) noExt) (pk2 cb))
    have e4 := CLe_jmp V lb (jmpC (fairL.foldl (exec I.oracle (fun _ => false) noExt) (pk2 cb)))
    exact CLe_trans (CLe_trans (CLe_trans (CLe_trans bC e1) e2) e3) e4
  have hlab1 : LabOK lb c₁ := by
    unfold LabOK; rw [c1mem.1, c1mem.2.2.2]; exact hout.2.2.2.2

  have hc1 : ∀ r, r ≠ 400 → r ≠ 401 → r ≠ 840 → r ≠ 812 → c₁.N r = c.N r := by
    intro r h1 h2 h3 h4; rw [c1N r h1 h2, bN r h3 h4]
  set P := ∏ f ∈ Ico j (t - 1), cN Δ lam I c f with hPdef
  set Sg := ∑ f ∈ Ico j (t - 1), φN Δ lam κ Ψ c f with hSgdef
  have hcurtop : frCur Δ c (t - 1) ≤ Δ + 1 := by
    have := (htop hjt).2.2.2.2 (by omega); exact Nat.le_succ_of_le this
  have hcurB := pop_cur Δ lam I hs hI lb j c₀ hcur0 c hout hst hjt hcurtop
  rw [← htdef] at hcurB
  have hFt2 : fsz Δ * (t - 1) + fsz Δ ≤ fsz Δ * (t + 1) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨c₁, hpre, by omega, by omega, by omega, ?_, ?_, hlab1,
    (1 + sgn (c.N 811) * P) / 2, (1 + -sgn (c.N 811) * P) / 2, Sg, Sg, True, True, ?_, ?_⟩
  · have := c1C.1; have := Nat.mul_le_mul_right (Ch V) (show 10 ≤ 100 by norm_num); omega
  · have := c1C.2; have := Nat.mul_le_mul_right (Ch V + lb) (show 10 ≤ 100 by norm_num); omega
  · intro c' hb hlab'
    obtain ⟨eN, eLA, eLm, eNm, eAm, eres, e402⟩ := bern_facts hb
    have q : ∀ r, r / 100 ≠ 4 → r ≠ 400 → r ≠ 401 → r ≠ 840 → r ≠ 812 → c'.N r = c.N r :=
      fun r h0 h1 h2 h3 h4 => by rw [eN r h0, hc1 r h1 h2 h3 h4]
    have q813 : c'.N 813 = 2 := (q 813 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).trans h2
    have q850 : c'.N 850 = 2 := (q 850 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).trans h850
    have q851 : c'.N 851 = 3 := (q 851 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).trans h851
    have q14 : c'.N 14 = 1 := (q 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).trans h14
    have q9 : c'.N 9 = fsz Δ := (q 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).trans hFS
    have q810 : c'.N 810 = t := q 810 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    have q800 : c'.N 800 = j := (q 800 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).trans h800
    have q811 : c'.N 811 = c.N 811 := q 811 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    have q812 : c'.N 812 = fsz Δ * (t - 1) := by
      rw [eN 812 (by norm_num), c1N 812 (by norm_num) (by norm_num), b812, hFS]
    have qNm : c'.Nm = c.Nm := by rw [eNm, c1mem.2.1]
    have qLm : c'.Lm = c.Lm := by rw [eLm, c1mem.1]
    have qAm : c'.Am = c.Am := by rw [eAm, c1mem.2.2.1]
    have hrf' : RegFrame bsFac [] c c' := rf_trans hrf1 (rf_mono hb.1 (by decide))

    have pop_all : ∀ w : Config, (∀ r, r ≠ 811 → w.N r = c'.N r) → w.Nm = c'.Nm →
        w.Lm = c'.Lm → w.Am = c'.Am → w.result = c'.result → w.N 811 ≤ 1 →
        RegFrame bsFac [] c' w → LabOK lb w → ∀ (k : ℕ) (c'' : Config),
        c'' = Nat.iterate jmpC k (fcPop.foldl (exec I.oracle (fun _ => false) noExt) w) →
        Inv Δ lam I lb j c₀ c'' ∧ Valid Δ j c'' ∧ Pi Δ lam I j c'' = P ∧
          Phi Δ lam κ Ψ j c'' = Sg ∧ c''.N 811 = w.N 811 ∧
          CLe (9 + k) V lb w c'' := by
      intro w wN wNm wLm wAm wres w811 wrf wlab k c'' hc''
      have w810 : w.N 810 = t := by rw [wN 810 (by norm_num), q810]
      have w14 : w.N 14 = 1 := by rw [wN 14 (by norm_num), q14]
      have w812 : w.N 812 = fsz Δ * (t - 1) := by rw [wN 812 (by norm_num), q812]
      have w9 : w.N 9 = fsz Δ := by rw [wN 9 (by norm_num), q9]
      have wm : w.Nm (w.N 812 - w.N 9 + 1) ≤ V := by
        rw [w812, w9, wNm, qNm]; omega
      obtain ⟨z810, z813, z815, z814, zN, zNm, zLm, zAm, zL, zres, zC⟩ :=
        pop_post I.oracle w V lb (by omega) w14 (by rw [w812]; omega) (by rw [w9]; omega) wm
          (by omega)
      set z := fcPop.foldl (exec I.oracle (fun _ => false) noExt) w with hz
      have it : ∀ k : ℕ, (Nat.iterate jmpC k z).N = z.N ∧ (Nat.iterate jmpC k z).L = z.L ∧
          (Nat.iterate jmpC k z).A = z.A ∧ (Nat.iterate jmpC k z).Nm = z.Nm ∧
          (Nat.iterate jmpC k z).Lm = z.Lm ∧ (Nat.iterate jmpC k z).Am = z.Am ∧
          (Nat.iterate jmpC k z).result = z.result ∧ CLe k V lb z (Nat.iterate jmpC k z) := by
        intro k
        induction k with
        | zero => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, CLe_refl V lb z⟩
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := ih
          refine ⟨i1, i2, i3, i4, i5, i6, i7, ?_⟩
          have := CLe_trans i8 (CLe_jmp V lb (Nat.iterate jmpC k z))
          exact this
      obtain ⟨iN, iL, iA, iNm, iLm, iAm, ires, iC⟩ := it k
      rw [← hc''] at iN iL iA iNm iLm iAm ires iC
      have zrf : RegFrame bsFac [] w z :=
        rf_dexec bsFac (by decide) (fSeq_dexec fcPop (by simp [fcPop]) w)
      have hrf'' : RegFrame bsFac [] c c'' := by
        refine rf_trans (rf_trans hrf' wrf) (rf_trans zrf ?_)
        exact ⟨fun i _ _ => by rw [iN], fun i _ => by rw [iL, iA]; exact ⟨rfl, rfl⟩, ires⟩
      have hlab'' : LabOK lb c'' := by
        unfold LabOK; rw [iL, iLm, zL, zLm]; exact wlab
      have hout'' : Out Δ lb j c₀ c'' := out_of hout hrf'' (by
        intro a _; rw [iLm, iNm, iAm, zLm, zNm, zAm, wLm, wNm, wAm, qLm, qNm, qAm]
        exact ⟨rfl, rfl, rfl⟩) hlab''
      have hzN : ∀ r, r ≠ 810 → r ≠ 813 → r ≠ 815 → r ≠ 859 → r ≠ 844 → r ≠ 860 → r ≠ 861 →
          r ≠ 814 → r ≠ 811 → c''.N r = c'.N r := by
        intro r a1 a2 a3 a4 a5 a6 a7 a8 a9
        rw [iN, zN r a1 a2 a3 a4 a5 a6 a7 a8, wN r a9]
      obtain ⟨i1, i2, i3, i4⟩ := pop_abs Δ lam I hs hI κ Ψ lb j c₀ c c'' hst hjt hout''
        (by rw [iLm, zLm, wLm, qLm]) (by rw [iNm, zNm, wNm, qNm])
        (by rw [hzN 800 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num), q800])
        (by rw [hzN 850 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num), q850])
        (by rw [hzN 851 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num), q851])
        (by rw [iN, z810, w810])
        (by rw [iN, z813]) (by rw [iN, z815])
        (by rw [iN, z814, w812, w9, wNm, qNm, addr_pop]; rfl)
        (by rw [iN, zN 811 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)]; exact w811)
      refine ⟨i1, i2, i3, i4, ?_, ?_⟩
      · rw [iN, zN 811 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)]
      · have := CLe_trans zC iC; exact this
    have q811' : c'.N 811 ≤ 1 := by rw [q811]; exact h811
    have hpk : ∀ x : Config, (pk2 x).N = x.N ∧ (pk2 x).L = x.L ∧ (pk2 x).A = x.A ∧
        (pk2 x).Nm = x.Nm ∧ (pk2 x).Lm = x.Lm ∧ (pk2 x).Am = x.Am ∧ (pk2 x).result = x.result :=
      pk2_regs
    have cP : CLe 4 V lb c' ((Cond.njz 402).after (pk2 c')) :=
      CLe_trans (CLe_pk2 V lb c' (by omega) (by omega) (by omega))
        (CLe_njz V lb 402 _ (by rw [(hpk c').1]; omega))
    have hKw' : 20 * Ch V ≤ Kw t := by
      have := Nat.mul_le_mul_right (Ch V) (show 20 ≤ 100 by norm_num); omega
    have hKb' : 20 * (Ch V + lb) ≤ Kb t := by
      have := Nat.mul_le_mul_right (Ch V + lb) (show 20 ≤ 100 by norm_num); omega
    rcases (show c'.N 402 = 0 ∨ c'.N 402 = 1 by omega) with h0 | h1
    · set w := exec I.oracle (fun _ => false) noExt ((Cond.njz 402).after (pk2 c'))
        (.sub 811 14 811) with hw
      have wN : ∀ r, r ≠ 811 → w.N r = c'.N r := by
        intro r hr
        simp [hw, exec, Config.next, Config.charge, Cond.after, Function.update_apply, hr,
          (hpk c').1]
      have w811 : w.N 811 = 1 - c.N 811 := by
        simp [hw, exec, Config.next, Config.charge, Cond.after, (hpk c').1, q14, q811]
      have wmem : w.Nm = c'.Nm ∧ w.Lm = c'.Lm ∧ w.Am = c'.Am ∧ w.L = c'.L ∧ w.A = c'.A ∧
          w.result = c'.result := by
        simp [hw, exec, Config.next, Config.charge, Cond.after, (hpk c').2]
      have wC : CLe 5 V lb c' w := CLe_trans cP (show CLe 1 V lb _ w by
        have := exec_cost (O := I.oracle) (ω := fun _ => false) (ξ := noExt) V lb
          ((Cond.njz 402).after (pk2 c')) (.sub 811 14 811) (by
            simp only [OpsLe, Cond.after, Config.charge, (hpk c').1]; omega)
        unfold CLe; rw [hw]; omega)
      have wrf : RegFrame bsFac [] c' w :=
        ⟨fun i hi _ => wN i (by intro h; subst h; exact hi (by decide)),
          fun i _ => by rw [wmem.2.2.2.1, wmem.2.2.2.2.1]; exact ⟨rfl, rfl⟩, wmem.2.2.2.2.2⟩
      have wlab : LabOK lb w := by unfold LabOK; rw [wmem.2.2.2.1, wmem.2.1]; exact hlab'
      obtain ⟨i1, i2, i3, i4, i5, iC⟩ := pop_all w wN wmem.1 wmem.2.1 wmem.2.2.1
        wmem.2.2.2.2.2 (by rw [w811]; omega) wrf wlab 2 _ rfl
      refine ⟨_, ?_, i1, ?_, ?_, ?_, ?_, ?_⟩
      · rw [fcPost_eq]
        exact ch4_2 c' q813 q850 q851 (DExec.iteT _ _ _ _ _
          (by simp [pk2, pk1, Cond.holds, Cond.after, Config.charge, h0])
          (DExec.seq _ _ _ _ _ (DExec.ins _ _ (by simp)) (fSeq_dexec fcPop (by simp [fcPop]) _)))
      · have := (CLe_trans wC iC).1; omega
      · have := (CLe_trans wC iC).2; omega
      · rw [if_neg (by omega)]; unfold Jv; rw [i3, i5, w811, sgn_flip _ h811]
      · rw [if_neg (by omega)]; exact i4
      · rw [if_neg (by omega)]; exact iff_of_true i2 trivial
    · set w := (Cond.njz 402).after (pk2 c') with hw
      have wN : ∀ r, r ≠ 811 → w.N r = c'.N r := by
        intro r _; simp [hw, Cond.after, Config.charge, (hpk c').1]
      have wmem : w.N 811 = c'.N 811 ∧ w.Nm = c'.Nm ∧ w.Lm = c'.Lm ∧ w.Am = c'.Am ∧ w.L = c'.L ∧
          w.A = c'.A ∧ w.result = c'.result := by
        simp [hw, Cond.after, Config.charge, (hpk c').1, (hpk c').2]
      have wrf : RegFrame bsFac [] c' w :=
        ⟨fun i _ _ => by rw [hw]; simp [Cond.after, Config.charge, (hpk c').1],
          fun i _ => by rw [wmem.2.2.2.2.1, wmem.2.2.2.2.2.1]; exact ⟨rfl, rfl⟩,
          wmem.2.2.2.2.2.2⟩
      have wlab : LabOK lb w := by unfold LabOK; rw [wmem.2.2.2.2.1, wmem.2.2.1]; exact hlab'
      obtain ⟨i1, i2, i3, i4, i5, iC⟩ := pop_all w wN wmem.2.1 wmem.2.2.1 wmem.2.2.2.1
        wmem.2.2.2.2.2.2 (by rw [wmem.1]; exact q811') wrf wlab 3 _ rfl
      refine ⟨_, ?_, i1, ?_, ?_, ?_, ?_, ?_⟩
      · rw [fcPost_eq]
        exact ch4_2 c' q813 q850 q851 (DExec.iteF _ _ _ _ _
          (by simp [pk2, pk1, Cond.holds, Cond.after, Config.charge, h1])
          (fSeq_dexec fcPop (by simp [fcPop]) _))
      · have := (CLe_trans cP iC).1; omega
      · have := (CLe_trans cP iC).2; omega
      · rw [if_pos h1]; unfold Jv; rw [i3, i5, wmem.1, q811]
      · rw [if_pos h1]; exact i4
      · rw [if_pos h1]; exact iff_of_true i2 trivial
  · intro _
    refine ⟨fun _ => trivial, fun _ => trivial, ?_, ?_⟩
    · have hcT : cT Δ lam I c (c.N 810 - 1) = 0 := by unfold cT; simp [h2]
      unfold Jv; rw [Pi_top Δ lam I j c hjt, hcT, c1400, c1401]
      push_cast; ring
    · have hφ : φT Δ lam κ Ψ c (c.N 810 - 1) = κ (c.N 810 - 1) := by unfold φT; simp [h2]
      rw [Phi_top Δ lam κ Ψ j c hjt, hφ, c1400, c1401]
      simp only [← htdef]; push_cast; linarith

end Fair

end FAC
end HCLS

end

section
namespace HCLS
namespace FAC
open HardCoreLocalSampling.Local Finset

section Top
variable (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (hs : Standing Δ lam) (hI : ValidInput I Δ)

include hs hI in
theorem top_loc (c : Config) (f : ℕ) (hok : FrOK Δ lam I c f)
    (hq : (c.N 830, c.N 831, c.N 832, c.N 833) =
      locO Δ lam I (ctxOf Δ c f) (frV Δ c f) (frOwn Δ c f)) :
    c.N 831 ≤ c.N 832 ∧ c.N 832 ≤ c.N 833 ∧ 0 < c.N 833 ∧ c.N 833 ≤ Qmax Δ lam ∧
      c.N 830 ≤ 1 ∧ (c.N 831 < c.N 832 → 1 ≤ frD Δ c f) := by
  obtain ⟨hN, hUs, -, -⟩ := hok
  have nf := node_facts Δ lam I hs hI _ _ _ hN
  have hd : frD Δ c f = (usO Δ I (ctxOf Δ c f) (frV Δ c f)).length := by
    rw [← frUs_length, hUs]
  obtain ⟨e0, e1, e2, e3⟩ : c.N 830 = (locO Δ lam I (ctxOf Δ c f) (frV Δ c f) (frOwn Δ c f)).1 ∧
      c.N 831 = (locO Δ lam I (ctxOf Δ c f) (frV Δ c f) (frOwn Δ c f)).2.1 ∧
      c.N 832 = (locO Δ lam I (ctxOf Δ c f) (frV Δ c f) (frOwn Δ c f)).2.2.1 ∧
      c.N 833 = (locO Δ lam I (ctxOf Δ c f) (frV Δ c f) (frOwn Δ c f)).2.2.2 := by
    rw [← hq]; exact ⟨rfl, rfl, rfl, rfl⟩
  rw [e0, e1, e2, e3, hd]
  exact ⟨nf.2.2.2.2.2.2.2.1, nf.2.2.2.2.2.2.2.2.1, nf.2.2.2.2.2.2.1, nf.2.2.2.2.2.2.2.2.2.2.1,
    nf.2.2.2.2.2.2.2.2.2.1, nf.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

theorem topok_of (c c'' : Config) (hF : FEq Δ c c'' (c.N 810 - 1)) (ht : c''.N 810 = c.N 810)
    (hok : FrOK Δ lam I c (c.N 810 - 1)) (hcur : frCur Δ c (c.N 810 - 1) ≤ Δ)
    (h813 : c''.N 813 = 2 ∨ c''.N 813 = 3)
    (h3 : c''.N 813 = 3 → c''.N 814 ≤ frD Δ c (c.N 810 - 1) ∧ c''.N 815 ≤ 1) :
    TopOK Δ lam I c'' := by
  unfold TopOK; rw [ht]
  refine ⟨fun h => by omega, fun _ => by rw [hF.frok]; exact hok, fun h => by omega,
    fun h => by rw [hF.2.2.1]; exact h3 h, fun _ => by rw [hF.2.2.2.1]; exact hcur⟩

end Top

section Stage2
variable (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (hs : Standing Δ lam) (hI : ValidInput I Δ)
  (κ Ψ : ℕ → ℝ) (hκ : ∀ f, 0 ≤ κ f) (lb j : ℕ) (c₀ : Config)
  (hO : OracleOK I.oracle Δ lb) (hP0 : ParamsOK Δ lam c₀) (node : Stmt)

def s2L : List Instr := [.sub 400 832 831, .sub 401 833 831]
def s2P : List Instr := [.nconst 813 3, .nconst 814 0, .nconst 815 0]

include hs hI hκ hO hP0 in
theorem step_stage2 (c : Config) (hinv : Inv Δ lam I lb j c₀ c) (hjt : j < c.N 810)
    (h1 : c.N 813 = 1) (V : ℕ) (hV : fsz Δ * (c.N 810 + 1) + Δ + 4 ≤ V)
    (hVQ : Qmax Δ lam ≤ V) (Qb : ℕ) (hQb : Qmax Δ lam ≤ Qb)
    (Kw Kb : ℕ → ℕ) (hKw : 100 * Ch V ≤ Kw (c.N 810))
    (hKb : 100 * (Ch V + lb) ≤ Kb (c.N 810)) :
    StepOK Δ lam I κ Ψ lb j c₀ node Qb Kw Kb c := by
  unfold StepOK
  obtain ⟨hout, h800, -, h811, -, h850, h851, hst, htop⟩ := hinv
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hFS⟩ := par_of hout hP0
  have h14 : c.N 14 = 1 := (par_of hout hP0).2.1
  have hFS8 := fsz_ge Δ
  obtain ⟨-, hokT, hlocT, -, hcurT⟩ := htop hjt
  have hok := hokT (by omega)
  have hcurt := hcurT (by omega)
  obtain ⟨l12, l23, l3, l3Q, -, ld⟩ :=
    top_loc Δ lam I hs hI c (c.N 810 - 1) hok (hlocT h1)
  set t := c.N 810 with htdef
  have hVt : t ≤ V := by nlinarith
  obtain ⟨b840, b812, bN, bL, bA, bNm, bLm, bAm, bres, bC⟩ :=
    base_facts I.oracle c V lb h14 (by omega) hVt (by rw [hFS]; nlinarith) (by omega)
  set cb := fcBase.foldl (exec I.oracle (fun _ => false) noExt) ((Cond.njlt 800 810).after c)
    with hcb
  have hcb813 : cb.N 813 = 1 := by rw [bN 813 (by decide) (by decide)]; exact h1
  have hcb850 : cb.N 850 = 2 := by rw [bN 850 (by decide) (by decide)]; exact h850
  set y₀ := s2L.foldl (exec I.oracle (fun _ => false) noExt) (pk1 cb) with hy₀
  have hpk : ∀ x : Config, (pk1 x).N = x.N ∧ (pk1 x).L = x.L ∧ (pk1 x).A = x.A ∧
      (pk1 x).Nm = x.Nm ∧ (pk1 x).Lm = x.Lm ∧ (pk1 x).Am = x.Am ∧ (pk1 x).result = x.result :=
    pk1_regs
  have y400 : y₀.N 400 = c.N 832 - c.N 831 := by
    simp [hy₀, s2L, exec, Config.next, Config.charge, (hpk cb).1,
      bN 832 (by decide) (by decide), bN 831 (by decide) (by decide)]
  have y401 : y₀.N 401 = c.N 833 - c.N 831 := by
    simp [hy₀, s2L, exec, Config.next, Config.charge, (hpk cb).1,
      bN 833 (by decide) (by decide), bN 831 (by decide) (by decide)]
  have yN : ∀ r, r ≠ 400 → r ≠ 401 → y₀.N r = cb.N r := by
    intro r a b
    simp [hy₀, s2L, exec, Config.next, Config.charge, (hpk cb).1, Function.update_apply, a, b]
  have ymem : y₀.Lm = c.Lm ∧ y₀.Nm = c.Nm ∧ y₀.Am = c.Am ∧ y₀.L = c.L ∧ y₀.A = c.A ∧
      y₀.result = c.result := by
    simp [hy₀, s2L, exec, Config.next, Config.charge, (hpk cb).2, bLm, bNm, bAm, bL, bA, bres]
  have yC : CLe 7 V lb c y₀ := by
    have e1 := CLe_pk1 V lb cb (by omega) (by omega)
    have e2 := CLe_fold (O := I.oracle) V lb s2L (pk1 cb) (by
      simp [OpsAll, OpsLe, s2L, exec, Config.next, Config.charge, (hpk cb).1,
        bN 832 (by decide) (by decide), bN 831 (by decide) (by decide),
        bN 833 (by decide) (by decide)]
      omega)
    exact CLe_trans (CLe_trans bC e1) e2

  obtain ⟨c₁, hd, c1400, c1401, c1N, c1mem, c1C⟩ : ∃ c₁ : Config,
      (∀ S0, DExec I.oracle noExt (.seq (fSeq fcBase) (ch4 S0 fcStage2Pre fcFairPre fcSampPre))
        ((Cond.njlt 800 810).after c) c₁) ∧
      c₁.N 400 = c.N 832 - c.N 831 ∧
      c₁.N 401 = (if c.N 833 - c.N 831 = 0 then 1 else c.N 833 - c.N 831) ∧
      (∀ r, r ≠ 400 → r ≠ 401 → c₁.N r = cb.N r) ∧
      (c₁.Lm = c.Lm ∧ c₁.Nm = c.Nm ∧ c₁.Am = c.Am ∧ c₁.L = c.L ∧ c₁.A = c.A ∧
        c₁.result = c.result) ∧ CLe 10 V lb c c₁ := by
    have yC1 : CLe 1 V lb y₀ ((Cond.njz 401).after y₀) := CLe_njz V lb 401 y₀ (by omega)
    by_cases hz : c.N 833 - c.N 831 = 0
    · refine ⟨jmpC (exec I.oracle (fun _ => false) noExt ((Cond.njz 401).after y₀) (.nconst 401 1)),
        fun S0 => DExec.seq _ _ _ _ _ (fSeq_dexec _ (by simp [fcBase]) _) (ch4_1 cb hcb813 hcb850
          (DExec.seq _ _ _ _ _ (fSeq_dexec s2L (by simp [s2L]) _)
            (DExec.iteT _ _ _ _ _ (by show decide (y₀.N 401 = 0) = true; simp [y401, hz]) (DExec.ins _ _ (by simp))))),
        ?_, ?_, ?_, ?_, ?_⟩
      · simp [jmpC, exec, Config.next, Config.charge, Cond.after, y400]
      · simp [jmpC, exec, Config.next, Config.charge, Cond.after, hz]
      · intro r a b
        simp [jmpC, exec, Config.next, Config.charge, Cond.after, Function.update_apply, b, yN r a b]
      · simp [jmpC, exec, Config.next, Config.charge, Cond.after, ymem]
      · have e := exec_cost (O := I.oracle) (ω := fun _ => false) (ξ := noExt) V lb
          ((Cond.njz 401).after y₀) (.nconst 401 1) (by simp only [OpsLe]; omega)
        have e' : CLe 1 V lb ((Cond.njz 401).after y₀)
            (exec I.oracle (fun _ => false) noExt ((Cond.njz 401).after y₀) (.nconst 401 1)) := by
          unfold CLe; omega
        exact CLe_trans (CLe_trans (CLe_trans yC yC1) e') (CLe_jmp V lb _)
    · refine ⟨jmpC (jmpC ((Cond.njz 401).after y₀)),
        fun S0 => DExec.seq _ _ _ _ _ (fSeq_dexec _ (by simp [fcBase]) _) (ch4_1 cb hcb813 hcb850
          (DExec.seq _ _ _ _ _ (fSeq_dexec s2L (by simp [s2L]) _)
            (DExec.iteF _ _ _ _ _ (by show decide (y₀.N 401 = 0) = false; simp [y401, hz]) (DExec.skip _)))),
        ?_, ?_, ?_, ?_, ?_⟩
      · simp [jmpC, Config.charge, Cond.after, y400]
      · simp [jmpC, Config.charge, Cond.after, y401, hz]
      · intro r a b
        simp [jmpC, Config.charge, Cond.after, yN r a b]
      · simp [jmpC, Config.charge, Cond.after, ymem]
      · exact CLe_trans (CLe_trans (CLe_trans yC yC1) (CLe_jmp V lb _)) (CLe_jmp V lb _)
  have hpre : DExec I.oracle noExt (fcPre node) ((Cond.njlt 800 810).after c) c₁ := by
    rw [fcPre_eq]; exact hd _
  have hrf1 : RegFrame bsFac [] c c₁ :=
    rf_trans (rf_charge bsFac c _ _) (rf_dexec bsFac (by decide) (hd .skip))
  have hlab1 : LabOK lb c₁ := by
    unfold LabOK; rw [c1mem.1, c1mem.2.2.2.1]; exact hout.2.2.2.2
  have hc1 : ∀ r, r ≠ 400 → r ≠ 401 → r ≠ 840 → r ≠ 812 → c₁.N r = c.N r := by
    intro r a b d e; rw [c1N r a b, bN r d e]

  set f0 := t - 1 with hf0
  set d := frD Δ c f0 with hd0
  set x := xs Δ lam c f0 with hx0
  set z := zs Δ lam I c f0 with hz0
  set P := ∏ f ∈ Ico j f0, cN Δ lam I c f with hPdef
  set Sg := ∑ f ∈ Ico j f0, φN Δ lam κ Ψ c f with hSgdef
  have hg := (FrOK_facts Δ lam I hs hI c f0 hok).2.1
  have hq0 : 0 < c₁.N 401 := by rw [c1401]; split_ifs <;> omega
  refine ⟨c₁, hpre, by rw [c1400, c1401]; split_ifs <;> omega, hq0,
    by rw [c1401]; split_ifs <;> omega, ?_, ?_, hlab1,
    (1 + sgn (c.N 811) * (P * samp d x z 0 0)) / 2, (1 + sgn (c.N 811) * (P * 0)) / 2,
    Sg + (κ f0 * itt d x 0 0 + mm d x 0 0 * Ψ (f0 + 1)), Sg + κ f0, 1 ≤ d, True, ?_, ?_⟩
  · have := c1C.1; have := Nat.mul_le_mul_right (Ch V) (show 10 ≤ 100 by norm_num); omega
  · have := c1C.2; have := Nat.mul_le_mul_right (Ch V + lb) (show 10 ≤ 100 by norm_num); omega
  · intro c' hb hlab'
    obtain ⟨eN, eLA, eLm, eNm, eAm, eres, e402⟩ := bern_facts hb
    have q : ∀ r, r / 100 ≠ 4 → r ≠ 400 → r ≠ 401 → r ≠ 840 → r ≠ 812 → c'.N r = c.N r :=
      fun r h0 a b d e => by rw [eN r h0, hc1 r a b d e]
    have q813 : c'.N 813 = 1 :=
      (q 813 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans h1
    have q850 : c'.N 850 = 2 :=
      (q 850 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans h850
    have q851 : c'.N 851 = 3 :=
      (q 851 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans h851
    have qNm : c'.Nm = c.Nm := by rw [eNm, c1mem.2.1]
    have qLm : c'.Lm = c.Lm := by rw [eLm, c1mem.1]
    have qAm : c'.Am = c.Am := by rw [eAm, c1mem.2.2.1]
    have hrf' : RegFrame bsFac [] c c' := rf_trans hrf1 (rf_mono hb.1 (by decide))
    have cP : CLe 3 V lb c' ((Cond.njz 402).after (pk1 c')) :=
      CLe_trans (CLe_pk1 V lb c' (by omega) (by omega))
        (CLe_njz V lb 402 _ (by rw [(hpk c').1]; omega))
    have hKw' : 20 * Ch V ≤ Kw t := by
      have := Nat.mul_le_mul_right (Ch V) (show 20 ≤ 100 by norm_num); omega
    have hKb' : 20 * (Ch V + lb) ≤ Kb t := by
      have := Nat.mul_le_mul_right (Ch V + lb) (show 20 ≤ 100 by norm_num); omega

    have tail : ∀ c'' : Config, DExec I.oracle noExt fcPost c' c'' →
        (∀ r, r ≠ 813 → r ≠ 814 → r ≠ 815 → c''.N r = c'.N r) →
        c''.Nm = c'.Nm → c''.Lm = c'.Lm → c''.Am = c'.Am →
        (c''.N 813 = 2 ∨ c''.N 813 = 3) → (c''.N 813 = 3 → c''.N 814 = 0 ∧ c''.N 815 = 0) →
        Inv Δ lam I lb j c₀ c'' ∧
          Pi Δ lam I j c'' = P * cT Δ lam I c'' f0 ∧
          Phi Δ lam κ Ψ j c'' = Sg + φT Δ lam κ Ψ c'' f0 ∧ FEq Δ c c'' f0 := by
      intro c'' hdex hN hNm hLm hAm h813 h3
      have hrf'' : RegFrame bsFac [] c c'' := rf_trans hrf' (rf_dexec bsFac (by decide) hdex)
      have hlab'' : LabOK lb c'' := LabOK_DExec hO hdex hlab'
      have hL : c''.Lm = c.Lm := by rw [hLm, qLm]
      have hNN : c''.Nm = c.Nm := by rw [hNm, qNm]
      have hout'' : Out Δ lb j c₀ c'' := out_of hout hrf'' (by
        intro a _
        exact ⟨by rw [hL], by rw [hNN], by rw [hAm, qAm]⟩) hlab''
      have hF : FEq Δ c c'' f0 := memeq_FEq Δ hL hNN f0
      have qq : ∀ r, r / 100 ≠ 4 → r ≠ 400 → r ≠ 401 → r ≠ 840 → r ≠ 812 → r ≠ 813 → r ≠ 814 →
          r ≠ 815 → c''.N r = c.N r := fun r a b e g k l m n => by rw [hN r l m n, q r a b e g k]
      have t810 : c''.N 810 = t :=
        qq 810 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)
      obtain ⟨r1, r2, r3⟩ := regs_abs Δ lam I κ Ψ lb j c₀ c c'' hst hjt hout'' hL hNN
        ((qq 800 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)).trans h800)
        ((qq 850 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)).trans h850)
        ((qq 851 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)).trans h851) t810
        ((qq 811 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)).trans_le h811) (by omega)
        (topok_of Δ lam I c c'' hF t810 hok hcurt h813 (fun h => by
          obtain ⟨a, b⟩ := h3 h; rw [a, b]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩))
      exact ⟨r1, r2, r3, hF⟩
    have q811 : c'.N 811 = c.N 811 :=
      q 811 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rcases (show c'.N 402 = 0 ∨ c'.N 402 = 1 by omega) with h0 | h1'
    · set w := exec I.oracle (fun _ => false) noExt ((Cond.njz 402).after (pk1 c'))
        (.nconst 813 2) with hw
      have hdex : DExec I.oracle noExt fcPost c' (jmpC w) := by
        rw [fcPost_eq]
        exact ch4_1 c' q813 q850 (DExec.iteT _ _ _ _ _
          (by simp [pk1, Cond.holds, Cond.after, Config.charge, h0]) (DExec.ins _ _ (by simp)))
      have w813 : (jmpC w).N 813 = 2 := by
        simp [hw, jmpC, exec, Config.next, Config.charge, Cond.after]
      obtain ⟨r1, r2, r3, hF⟩ := tail (jmpC w) hdex
        (fun r a _ _ => by
          simp [hw, jmpC, exec, Config.next, Config.charge, Cond.after, Function.update_apply, a,
            (hpk c').1])
        (by simp [hw, jmpC, exec, Config.next, Config.charge, Cond.after, (hpk c').2])
        (by simp [hw, jmpC, exec, Config.next, Config.charge, Cond.after, (hpk c').2])
        (by simp [hw, jmpC, exec, Config.next, Config.charge, Cond.after, (hpk c').2])
        (Or.inl w813) (fun h => by omega)
      have wC : CLe 5 V lb c' (jmpC w) := by
        have e := exec_cost (O := I.oracle) (ω := fun _ => false) (ξ := noExt) V lb
          ((Cond.njz 402).after (pk1 c')) (.nconst 813 2) (by simp only [OpsLe]; omega)
        have e' : CLe 1 V lb ((Cond.njz 402).after (pk1 c')) w := by unfold CLe; rw [hw]; omega
        exact CLe_trans (CLe_trans cP e') (CLe_jmp V lb w)
      have hcT : cT Δ lam I (jmpC w) f0 = 0 := by unfold cT; rw [w813]; simp
      have hφT : φT Δ lam κ Ψ (jmpC w) f0 = κ f0 := by unfold φT; rw [w813]; simp
      refine ⟨jmpC w, hdex, r1, ?_, ?_, ?_, ?_, ?_⟩
      · have := wC.1; omega
      · have := wC.2; omega
      · rw [if_neg (by omega)]; unfold Jv; rw [r2, hcT]
        rw [show (jmpC w).N 811 = c.N 811 by
          simp [hw, jmpC, exec, Config.next, Config.charge, Cond.after, (hpk c').1, q811]]
      · rw [if_neg (by omega)]; rw [r3, hφT]
      · rw [if_neg (by omega)]
        exact iff_of_true (fun _ h => by rw [w813] at h; omega) trivial
    · set w := s2P.foldl (exec I.oracle (fun _ => false) noExt) ((Cond.njz 402).after (pk1 c'))
        with hw
      have hdex : DExec I.oracle noExt fcPost c' (jmpC (jmpC w)) := by
        rw [fcPost_eq]
        exact ch4_1 c' q813 q850 (DExec.iteF _ _ _ _ _
          (by simp [pk1, Cond.holds, Cond.after, Config.charge, h1'])
          (fSeq_dexec s2P (by simp [s2P]) _))
      have w813 : (jmpC (jmpC w)).N 813 = 3 := by
        simp [hw, s2P, jmpC, exec, Config.next, Config.charge, Cond.after]
      have w814 : (jmpC (jmpC w)).N 814 = 0 := by
        simp [hw, s2P, jmpC, exec, Config.next, Config.charge, Cond.after]
      have w815 : (jmpC (jmpC w)).N 815 = 0 := by
        simp [hw, s2P, jmpC, exec, Config.next, Config.charge, Cond.after]
      obtain ⟨r1, r2, r3, hF⟩ := tail (jmpC (jmpC w)) hdex
        (fun r a b e => by
          simp [hw, s2P, jmpC, exec, Config.next, Config.charge, Cond.after,
            Function.update_apply, a, b, e, (hpk c').1])
        (by simp [hw, s2P, jmpC, exec, Config.next, Config.charge, Cond.after, (hpk c').2])
        (by simp [hw, s2P, jmpC, exec, Config.next, Config.charge, Cond.after, (hpk c').2])
        (by simp [hw, s2P, jmpC, exec, Config.next, Config.charge, Cond.after, (hpk c').2])
        (Or.inr w813) (fun _ => ⟨w814, w815⟩)
      have wC : CLe 8 V lb c' (jmpC (jmpC w)) := by
        have e := CLe_fold (O := I.oracle) V lb s2P ((Cond.njz 402).after (pk1 c')) (by
          simp [OpsAll, OpsLe, s2P]; omega)
        exact CLe_trans (CLe_trans (CLe_trans cP e) (CLe_jmp V lb w)) (CLe_jmp V lb _)
      have hcT : cT Δ lam I (jmpC (jmpC w)) f0 = samp d x z 0 0 := by
        unfold cT; rw [w813, w814, w815]; simp only [show (3 : ℕ) ≠ 0 by norm_num,
          show (3 : ℕ) ≠ 1 by norm_num, show (3 : ℕ) ≠ 2 by norm_num, if_false]
        rw [hF.2.2.1, hF.xs_eq, hF.zs_eq]
      have hφT : φT Δ lam κ Ψ (jmpC (jmpC w)) f0 =
          κ f0 * itt d x 0 0 + mm d x 0 0 * Ψ (f0 + 1) := by
        unfold φT; rw [w813, w814, w815]; simp only [show (3 : ℕ) ≠ 0 by norm_num,
          show (3 : ℕ) ≠ 1 by norm_num, show (3 : ℕ) ≠ 2 by norm_num, if_false]
        rw [hF.2.2.1, hF.xs_eq]
      refine ⟨jmpC (jmpC w), hdex, r1, ?_, ?_, ?_, ?_, ?_⟩
      · have := wC.1; omega
      · have := wC.2; omega
      · rw [if_pos h1']; unfold Jv; rw [r2, hcT]
        rw [show (jmpC (jmpC w)).N 811 = c.N 811 by
          simp [hw, s2P, jmpC, exec, Config.next, Config.charge, Cond.after, (hpk c').1, q811]]
      · rw [if_pos h1']; rw [r3, hφT]
      · rw [if_pos h1']
        unfold Valid
        rw [w813, w815, show (jmpC (jmpC w)).N 810 = t by
          simp [hw, s2P, jmpC, exec, Config.next, Config.charge, Cond.after, (hpk c').1,
            q 810 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), ← htdef],
          hF.2.2.1]
        exact ⟨fun h => h hjt rfl rfl, fun h _ _ _ => h⟩
  · intro _
    have hw : (c₁.N 400 : ℝ) / c₁.N 401 = wT c := by
      unfold wT; rw [c1400, c1401]
      split_ifs with hz
      · have : c.N 832 - c.N 831 = 0 := by omega
        rw [this, hz]; simp
      · rfl
    obtain ⟨w0, w1⟩ := wT_facts c ⟨l12, l23⟩
    refine ⟨fun hp => ld (by rw [c1400] at hp; omega), fun _ => trivial, ?_, ?_⟩
    · have hcT : cT Δ lam I c f0 = wT c * samp d x z 0 0 := by
        unfold cT; rw [if_neg (by omega), if_pos h1]
      unfold Jv; rw [Pi_top Δ lam I j c hjt, ← hf0, hcT, hw]; ring
    · have hφT : φT Δ lam κ Ψ c f0 = 2 * κ f0 + wT c * (κ f0 * it00 d x + m00 d x * Ψ (f0 + 1)) := by
        unfold φT; rw [if_neg (by omega), if_pos h1]
      rw [Phi_top Δ lam κ Ψ j c hjt, ← hf0, hφT, hw]
      have hk := hκ f0
      by_cases hp : c.N 832 - c.N 831 = 0
      · have : wT c = 0 := by unfold wT; rw [hp]; simp
        rw [this]; linarith
      · have hd1 : 1 ≤ d := ld (by omega)
        rw [itt_restart hg hd1, mm_restart hg hd1]
        generalize κ f0 * it00 d x + m00 d x * Ψ (f0 + 1) = A
        linarith [mul_nonneg w0 hk]

end Stage2

end FAC
end HCLS

end

section
namespace HCLS
namespace FAC
open HardCoreLocalSampling.Local

def VC (Δ : ℕ) (lam : ℚ) : ℕ :=
  etaN Δ lam.num.toNat lam.den + etaD Δ lam.num.toNat lam.den + 2 ^ kP Δ lam + maxR Δ lam +
    scaleS (kP Δ lam) (maxR Δ lam)

def QS (Δ : ℕ) (lam : ℚ) : ℕ := etaD Δ lam.num.toNat lam.den * (2 ^ kP Δ lam + maxR Δ lam)

open Classical in

noncomputable def nodeK (node : Stmt) (Δ : ℕ) (lam : ℚ) : ℕ :=
  if h : NodeSpec node ∧ Standing Δ lam then Classical.choose (h.1.2 Δ lam h.2) else 0

theorem nodeK_spec (node : Stmt) (Δ : ℕ) (lam : ℚ) (hn : NodeSpec node) (hs : Standing Δ lam) :
    nodeK node Δ lam = Classical.choose (hn.2 Δ lam hs) := by
  unfold nodeK; rw [dif_pos ⟨hn, hs⟩]

end FAC
end HCLS

end

section
namespace HCLS
namespace FAC
open HardCoreLocalSampling.Local Finset

theorem FD_init_facts (O : Oracle) (c : Config) (h14 : c.N 14 = 1) :
    let cI := fcInit.foldl (exec O (fun _ => false) noExt) c
    cI.N 810 = c.N 800 + 1 ∧ cI.N 811 = 1 ∧ cI.N 813 = 0 ∧ cI.N 850 = 2 ∧ cI.N 851 = 3 ∧
    (∀ r, r ≠ 810 → r ≠ 811 → r ≠ 813 → r ≠ 850 → r ≠ 851 → r ≠ 812 → r ≠ 840 → r ≠ 841 →
      cI.N r = c.N r) ∧
    cI.L = c.L ∧ (∀ r, r ≠ 899 → cI.A r = c.A r) ∧ cI.result = c.result ∧ cI.Am = c.Am ∧
    cI.Lm = Function.update c.Lm (c.N 9 * c.N 800) (c.L 800) ∧
    cI.Nm = Function.update (Function.update c.Nm (c.N 9 * c.N 800 + 4) (c.N 801))
      (c.N 9 * c.N 800 + 5) (c.N 802) := by
  intro cI
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (simp [cI, fcInit, exec, Config.next, Config.charge, Function.update_apply, h14]; done)
  · intro r h1 h2 h3 h4 h5 h6 h7 h8
    simp [cI, fcInit, exec, Config.next, Config.charge, h1, h2, h3, h4, h5,
      h6, h7, h8]
  · intro r h1
    simp [cI, fcInit, exec, Config.next, Config.charge, h1]

theorem FD_scaleS_mono (k : ℕ) {a b : ℕ} (h : a ≤ b) : scaleS k a ≤ scaleS k b := by
  unfold scaleS
  apply Nat.sqrt_le_sqrt
  have : 2 ^ k + a ≤ 2 ^ k + b := by omega
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h) this

theorem FD_init_ops (O : Oracle) (c : Config) (V lb F : ℕ) (h14 : c.N 14 = 1) (h9 : c.N 9 = F)
    (h1 : c.N 800 + 1 ≤ V) (hF : F ≤ V) (h5 : F * c.N 800 + 5 ≤ V) (h801 : c.N 801 ≤ V)
    (h802 : c.N 802 ≤ V) (h3 : 3 ≤ V) (hL : Nat.size (c.L 800) ≤ lb) :
    OpsAll O V lb c fcInit := by
  simp only [fcInit, OpsAll, OpsLe, exec, Config.next, Config.charge, Function.update_apply,
    h14, h9]
  simp
  omega

section Init
variable (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (hs : Standing Δ lam) (hI : ValidInput I Δ)
  (κ Ψ : ℕ → ℝ) (lb : ℕ)

include hs hI in
theorem init_ok (c : Config) (hu : c.L 800 ∈ I.vertices) (hlab : LabOK lb c)
    (hPar : ParamsOK Δ lam c) (hcur : ∀ j' < c.N 800, frCur Δ c j' ≤ Δ + 1)
    (hD : (⟨c.L 800, hu⟩ : I.vertices) ∉ ctxD I (ctxOf Δ c (c.N 800)))
    (hres : residualDegree I.graph (ctxD I (ctxOf Δ c (c.N 800))) ⟨c.L 800, hu⟩ ≤ Δ - 1)
    (hr : c.N 801 = unfoldR I.graph lam (kP Δ lam) (hP Δ lam) (ctxD I (ctxOf Δ c (c.N 800)))
      ⟨c.L 800, hu⟩)
    (hS : c.N 802 = scaleS (kP Δ lam) (c.N 801)) (V : ℕ)
    (hV : fsz Δ * (c.N 800 + 1) + Δ + 16 ≤ V) (hVc : VC Δ lam ≤ V) :
    let cI := fcInit.foldl (exec I.oracle (fun _ => false) noExt) c
    Inv Δ lam I lb (c.N 800) c cI ∧ Valid Δ (c.N 800) cI ∧ cI.N 810 = c.N 800 + 1 ∧
      Jv Δ lam I (c.N 800) cI = (1 + zOf (etaQ Δ lam) (kP Δ lam) (c.N 801)
        (deletionOdds I.graph (lam : ℝ) (ctxD I (ctxOf Δ c (c.N 800))) ⟨c.L 800, hu⟩)) / 2 ∧
      Phi Δ lam κ Ψ (c.N 800) cI = Ψ (c.N 800) ∧ CLe 16 V lb c cI := by
  intro cI
  have h14 : c.N 14 = 1 := hPar.2.1
  have h9 : c.N 9 = fsz Δ := hPar.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨i810, i811, i813, i850, i851, iN, iL, iA, ires, iAm, iLm, iNm⟩ :=
    FD_init_facts I.oracle c h14
  change cI.N 810 = c.N 800 + 1 at i810
  change cI.N 811 = 1 at i811
  change cI.N 813 = 0 at i813
  change cI.N 850 = 2 at i850
  change cI.N 851 = 3 at i851
  change ∀ r, r ≠ 810 → r ≠ 811 → r ≠ 813 → r ≠ 850 → r ≠ 851 → r ≠ 812 → r ≠ 840 → r ≠ 841 →
    cI.N r = c.N r at iN
  change cI.L = c.L at iL
  change ∀ r, r ≠ 899 → cI.A r = c.A r at iA
  change cI.result = c.result at ires
  change cI.Am = c.Am at iAm
  change cI.Lm = _ at iLm
  change cI.Nm = _ at iNm
  set j := c.N 800 with hj
  have hfb : c.N 9 * j = fb Δ j := by rw [h9]; rfl
  rw [hfb] at iLm iNm

  have hmem : MemBelow (fb Δ j) c cI := by
    intro a ha
    refine ⟨?_, ?_, ?_⟩
    · rw [iLm, Function.update_of_ne (by omega)]
    · rw [iNm, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    · rw [iAm]
  have hctx : ctxOf Δ cI j = ctxOf Δ c j := ctxOf_congr Δ j c cI hcur hmem
  have hV' : frV Δ cI j = c.L 800 := by
    unfold frV; rw [iLm, Function.update_self]
  have hOwn : frOwn Δ cI j = c.N 801 := by
    unfold frOwn; rw [iNm, Function.update_of_ne (by simp [oOwn]), Function.update_self]
  have hSown : frSown Δ cI j = c.N 802 := by
    unfold frSown; rw [iNm, Function.update_self]
  have hNode : NodeOK Δ lam I (ctxOf Δ cI j) (frV Δ cI j) (frOwn Δ cI j) := by
    rw [hctx, hV', hOwn]; exact ⟨hu, hD, hres, hr⟩
  have hFresh : FrFresh Δ lam I cI j := ⟨hNode, by rw [hSown, hOwn]; exact hS⟩
  have hmax : c.N 801 ≤ maxR Δ lam := by
    have := (node_facts Δ lam I hs hI _ _ _ hNode).2.2.1
    rwa [hOwn] at this
  have hj810 : cI.N 810 - 1 = j := by rw [i810]; omega
  have hfsz : 8 ≤ fsz Δ := by unfold fsz; omega
  refine ⟨⟨⟨?_, ?_, ires, memBelow_symm (memBelow_symm hmem), ?_⟩, ?_, by omega,
    by simp [i811], by simp [i813], i850, i851, ?_, ?_⟩, ?_, i810, ?_, ?_, ?_⟩
  · intro i hi
    apply iN <;> rintro rfl <;> exact hi (by decide)
  · intro i hi
    refine ⟨by rw [iL], iA i ?_⟩
    rintro rfl; exact hi (by decide)
  · refine ⟨fun i => by rw [iL]; exact hlab.1 i, fun a => ?_⟩
    rw [iLm, Function.update_apply]
    split_ifs
    · exact hlab.1 800
    · exact hlab.2 a
  · rw [iN 800 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]
  · intro f hf1 hf2; omega
  · intro _
    refine ⟨fun _ => by rw [hj810]; exact hFresh, fun h => absurd i813 h, fun h => ?_,
      fun h => ?_, fun h => absurd i813 h⟩
    · rw [i813] at h; exact absurd h (by decide)
    · rw [i813] at h; exact absurd h (by decide)
  · intro _ h; rw [i813] at h; exact absurd h (by decide)
  · have hjt : j < cI.N 810 := by omega
    unfold Jv Pi sgn cT
    simp only [i811, hj810, i813, Finset.Ico_self, Finset.prod_empty, hjt, if_true, one_mul]
    unfold zF
    rw [hctx, hV', hOwn, Rodds_val lam I _ ⟨c.L 800, hu⟩]
  · have hjt : j < cI.N 810 := by omega
    unfold Phi φT
    simp only [hj810, i813, Finset.Ico_self, Finset.sum_empty, hjt, if_true, zero_add]
  · have hM : maxR Δ lam ≤ VC Δ lam :=
      (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
    have hSM : scaleS (kP Δ lam) (maxR Δ lam) ≤ VC Δ lam := Nat.le_add_left _ _
    have hS2 : c.N 802 ≤ V := by
      rw [hS]; have := FD_scaleS_mono (kP Δ lam) hmax; omega
    have hR : c.N 801 ≤ V := by omega
    have hfj : fsz Δ * j + fsz Δ = fsz Δ * (j + 1) := by ring
    have hj1 : j + 1 ≤ fsz Δ * (j + 1) := by nlinarith
    have hV5 : fsz Δ * j + fsz Δ + Δ + 16 ≤ V := by rw [hfj]; exact hV
    have h5 : fsz Δ * c.N 800 + 5 ≤ V := by
      have : fsz Δ * c.N 800 = fsz Δ * j := rfl
      omega
    exact CLe_fold (O := I.oracle) V lb fcInit c
      (FD_init_ops I.oracle c V lb (fsz Δ) h14 h9 (by omega) (by omega) (by omega) hR hS2
        (by omega) (hlab.1 800))

end Init

end FAC
end HCLS

end


