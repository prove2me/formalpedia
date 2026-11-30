-- Prove2me | Definitions.hex_90.hex_9e.Def_PropTSP_P5b
-- name    : PropTSP_P5b
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T10:52:55.107032+00:00
-- url     : https://prove2.me/theorems/909e9155-8972-4609-ba36-c7b5167ea967
-- title:
--   Proportional TSP: restricted Held–Karp phase, part 3
-- statement:
--   Final part of the verified HL implementation of the restricted Held–Karp recursion (phase 5) for Theorem 1.1 of Fang–Guo–Lu–Yao. After $n$ relaxation rounds over the marked family, the table holds an optimal admissible path to every reachable entry. The program outputs a correct answer (an optimal admissible tour, or $0$) within $\mathrm{pf}(n)\,(|\mathcal F|+1)$ steps.
-- source:
--   Fang, Guo, Lu, Yao, Traveling Salesman Problem on Graphs with Proportional Independent Set (STOC'27 #481); formalization library for Theorem 1.1

import Definitions.hex_3f.hex_5a.Def_PropTSP_P5a2
import Definitions.hex_6c.hex_f5.Def_PropTSP_P5a1
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace PTSP.P5
open PTSP ProportionalTSP.Exact HState
open scoped Classical
def copyP : Stmt :=
  forLoop 626 632 (.seq (.nadd 627 625 626) (.seq (.nget 628 31 627) (.nset 32 626 628)))
theorem copyP_exec {ctx : Ctx} (σ : HState) (hM : σ.nat 625 + σ.nat 632 ≤ ctx.M) :
    ∃ σ', Exec ctx copyP σ σ' ∧
      (∀ p < σ.nat 632, σ'.arr 32 p = σ.arr 31 (σ.nat 625 + p)) ∧
      σ'.clk ≤ σ.clk + 5 * σ.nat 632 + 2 := by
  set L := σ.nat 632
  set B := σ.nat 625
  obtain ⟨τ, e, hτ⟩ := forLoop_exec (ctx := ctx) (i := 626) (hi := 632)
    (body := .seq (.nadd 627 625 626) (.seq (.nget 628 31 627) (.nset 32 626 628))) L
    (fun j τ => τ.nat 626 = j ∧ τ.nat 632 = L ∧ τ.nat 625 = B ∧
      (∀ p < j, τ.arr 32 p = σ.arr 31 (B + p)) ∧
      (∀ i, τ.arr 31 i = σ.arr 31 i) ∧ τ.clk ≤ σ.clk + 1 + 5 * j) σ
    (by norm_num) (by norm_num) (by omega)
    (by
      refine ⟨by simp, by simp [L], by simp [B], fun p hp => by omega, fun i => ?_, by simp⟩
      simp [arrAddr_eq_small])
    (fun j τ h => ⟨h.1, h.2.1⟩)
    (by
      intro j hj τ ⟨k1, k2, k3, k4, k5, k6⟩
      refine ⟨_, .seq _ _ _ _ _ (.nadd _ 627 625 626 (by norm_num) (by norm_num) (by norm_num)
          (by simp [k1, k3]; omega))
        (.seq _ _ _ _ _ (.nget _ 628 31 627 (by norm_num) (by norm_num) (by norm_num))
        (.nset _ 32 626 628 (by norm_num) (by norm_num) (by norm_num))), ?_, ?_⟩
      · simp [arrAddr_eq_small, small_eq_arrAddr, k1]
      refine ⟨by simp, by simp [arrAddr_eq_small, small_eq_arrAddr, k2],
        by simp [arrAddr_eq_small, small_eq_arrAddr, k3], ?_, ?_, by simp; omega⟩
      · intro p hp
        simp only [arr_def] at k4 k5 ⊢
        simp [arrAddr_eq_small, small_eq_arrAddr, k1, k3, arrAddr_eq_arrAddr]
        by_cases hpj : p = j
        · subst hpj; simp [k5]
        · rw [if_neg hpj]; exact k4 p (by omega)
      · intro i
        simp only [arr_def] at k5 ⊢
        simp [arrAddr_eq_small, small_eq_arrAddr, arrAddr_eq_arrAddr]
        exact k5 i)
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hτ
  exact ⟨τ.tick, e, fun p hp => k4 p hp, by simp; omega⟩
theorem copyP_wrN : ∀ a ∈ wrN copyP, a < 1024 := by decide
theorem copyP_wrA : wrA copyP = [32] := by decide
def procBody : Stmt :=
  .seq (mulS 622 630 0 623) (.seq (.nadd 622 622 631) (.seq (.nget 624 30 622)
    (.ite (.nle 603 624)
      (.seq (mulS 625 622 0 623) (.seq (.nget 632 33 622) (.seq copyP (extS 3 0))))
      .skip)))
def procU : Stmt := forLoop 631 0 procBody
def CovNow {n : ℕ} (G : SimpleGraph (Fin n)) (I : RAM.Input ℝ) (s : ℕ) (mk : ℕ → ℕ) (r : ℕ)
    (σ : HState) : Prop :=
  ∀ P, PA G s mk r P → ∀ v, P.getLast? = some v → Tgood I σ n (codeL P) v (costL I n P)
theorem CovNow.mono {n : ℕ} {G : SimpleGraph (Fin n)} {I : RAM.Input ℝ} {s : ℕ} {mk : ℕ → ℕ}
    {r : ℕ} {σ σ' : HState} (hs : s < n) (h : CovNow G I s mk r σ) (hm : Mono I n σ σ') :
    CovNow G I s mk r σ' := by
  intro P hP v hv
  obtain ⟨v', hg⟩ := PA.good hs hP
  exact (h P hP v hv).mono hm (hg.2.2.2.1 v (List.mem_of_getLast? hv))
theorem doneS_of_none {n : ℕ} {G : SimpleGraph (Fin n)} {I : RAM.Input ℝ} {s : ℕ} {mk : ℕ → ℕ}
    {r c u : ℕ} {σ : HState} (h : ∀ P', Rel G s mk r c u P' → False) (Pre : List ℕ) :
    DoneS G I s mk r c u σ Pre := fun B _ _ P' hP => absurd hP (fun h' => h P' h')
def procBodyC (n : ℕ) : ℕ := 11 * n + 20 + extCost 3 n
def procCost (n : ℕ) : ℕ := 2 + n * (procBodyC n + 2)
theorem procBody_wrN : ∀ a ∈ wrN procBody, (622 ≤ a ∧ a ≤ 628) ∨ a = 632 ∨
    (640 ≤ a ∧ a < 670) ∨ ScrW a := by
  intro a ha
  simp only [procBody, mulS, forLoop, copyP, wrN, List.mem_append, List.mem_cons,
    List.mem_nil_iff, List.nil_append, or_false] at ha
  by_cases h : a ∈ wrN (extS 3 0)
  · rcases extS_wrN 3 0 (by norm_num) a h with h' | h'
    · right; right; left; omega
    · right; right; right; exact h'
  · simp only [h, or_false] at ha; omega
theorem procBody_wrA : ∀ A ∈ wrA procBody, A = 30 ∨ A = 31 ∨ A = 32 ∨ A = 33 := by
  intro A hA
  simp only [procBody, mulS, forLoop, copyP, wrA, List.mem_append, List.mem_cons,
    List.mem_nil_iff, List.nil_append, or_false] at hA
  rcases hA with hA | hA
  · omega
  · exact extS_wrA 3 0 A hA
theorem procBody_noEmit : noEmit procBody := by
  simp only [procBody, mulS, forLoop, copyP, noEmit, true_and, and_true]
  exact extS_noEmit 3 0
end PTSP.P5

end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace PTSP.P5
open PTSP ProportionalTSP.Exact HState
open scoped Classical
theorem procBody_frame {ctx : Ctx} {σ σ' : HState} (h : Exec ctx procBody σ σ') :
    (∀ a, a < 622 ∨ a = 629 ∨ a = 630 ∨ a = 631 → σ'.nat a = σ.nat a) ∧
    (∀ A i, A < 64 → A ≠ 30 → A ≠ 31 → A ≠ 32 → A ≠ 33 → σ'.arr A i = σ.arr A i) ∧
    σ'.out = σ.out := by
  have hw : ∀ a ∈ wrN procBody, a < 1024 := fun a ha => by
    rcases procBody_wrN a ha with h | h | h | h
    · omega
    · omega
    · omega
    · unfold ScrW at h; omega
  refine ⟨fun a ha => frame_nat h (by omega) (fun hm => ?_), fun A i hA h1 h2 h3 h4 => ?_,
    (exec_frame h).2.2 procBody_noEmit⟩
  · rcases procBody_wrN a hm with h' | h' | h' | h'
    · omega
    · omega
    · omega
    · unfold ScrW at h'; omega
  · apply frame_arr h hA hw
    intro B hB; rcases procBody_wrA B hB with e | e | e | e <;> omega
set_option maxHeartbeats 1000000 in
theorem procBody_spec {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (s : ℕ)
    (mk : ℕ → ℕ) (r c u : ℕ) (hs : s < n) (σ : HState) (hu : u < n) (hσu : σ.nat 631 = u)
    (hc : ConstOK n mk σ) (hσc : σ.nat 630 = c) (hcb : c + 1 ≤ 2 ^ n) (hsnd : Snd G s σ)
    (hcov : CovNow G (graphInput G w) s mk r σ) :
    ∃ σ', Exec (ctxOf G w) procBody σ σ' ∧ Snd G s σ' ∧ Mono (graphInput G w) n σ σ' ∧
      DoneS G (graphInput G w) s mk r c u σ' [] ∧ σ'.clk ≤ σ.clk + procBodyC n := by
  set I := graphInput G w
  have hM : (ctxOf G w).M = Mb n := rfl
  have hsb := slot_bound hcb hu
  have hsqM := sq_le_Mb n
  obtain ⟨hc0, hc600, hc603, hc16⟩ := hc
  set slot := c * n + u
  have hslM : slot ≤ Mb n := by
    have : slot ≤ slot * n := Nat.le_mul_of_pos_right _ (by omega)
    omega
  obtain ⟨σ1, e1, h1, m1⟩ := mulS_exec (ctx := ctxOf G w) 622 630 0 623 σ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hσc, hc0, hM]; exact le_trans (Nat.le_add_right _ _) hslM) (by rw [hc0, hM]; omega)
  have f1 : ∀ a, a ≠ 622 → a ≠ 623 → σ1.nat a = σ.nat a := fun a h1 h2 => m1.1 a (by omega)
  set σ2 := (σ1.setN 622 (σ1.nat 622 + σ1.nat 631)).tick
  have e2 : Exec (ctxOf G w) (.nadd 622 622 631) σ1 σ2 :=
    .nadd _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by rw [h1, f1 631 (by norm_num) (by norm_num), hσc, hc0, hσu, hM]; exact hslM)
  have s2 : σ2.nat 622 = slot := by
    simp only [σ2, tick_nat, setN_nat, if_pos rfl]
    rw [h1, f1 631 (by norm_num) (by norm_num), hσc, hc0, hσu]; simp [slot]
  set σ3 := (σ2.setN 624 (σ2.arr 30 (σ2.nat 622))).tick
  have e3 : Exec (ctxOf G w) (.nget 624 30 622) σ2 σ3 := .nget _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have T1 : TabSame σ σ1 := TabSame.of_MOk m1 (fun a ha => by omega)
  have T3 : TabSame σ σ3 := T1.trans ((TabSame.setN_small (by norm_num)).trans
    (TabSame.setN_small (by norm_num)))
  have g3 : ∀ a, a ≠ 622 → a ≠ 623 → a ≠ 624 → σ3.nat a = σ.nat a := by
    intro a h1 h2 h3; simp only [σ3, σ2, tick_nat, setN_nat, if_neg h3, if_neg h1]; exact f1 a h1 h2
  have s3 : σ3.nat 624 = tval σ n c u := by
    simp only [σ3, tick_nat, setN_nat, if_pos rfl, s2]
    exact T1.val n c u ▸ (by simp [tval, σ2, arrAddr_eq_small, slot])
  have c3 : σ3.clk ≤ σ.clk + 3 * n + 5 := by
    have := m1.2.2.2; rw [hc0] at this; simp only [σ3, σ2, tick_clk, setN_clk]; omega
  by_cases hv : 1 ≤ tval σ n c u
  swap
  · have cf : ¬ (Cond.nle 603 624).eval σ3 := by
      simp only [Cond.eval, s3, g3 603 (by norm_num) (by norm_num) (by norm_num), hc603]; exact hv
    refine ⟨σ3.tick, .seq _ _ _ _ _ e1 (.seq _ _ _ _ _ e2 (.seq _ _ _ _ _ e3
      (.iteF _ _ _ _ _ (by simp [Cond.wf]) cf (.skip _)))),
      (T3.trans (TabSame.tick _)).snd hsnd, (T3.trans (TabSame.tick _)).mono I n, ?_, ?_⟩
    · apply doneS_of_none
      intro P' ⟨hP, hc', hl⟩
      have := (hcov P' hP u hl).1
      rw [hc'] at this; omega
    · simp only [tick_clk]; unfold procBodyC; omega
  have ct : (Cond.nle 603 624).eval σ3 := by
    simp only [Cond.eval, s3, g3 603 (by norm_num) (by norm_num) (by norm_num), hc603]; exact hv
  have hval : tval σ n c u ≠ 0 := by omega
  set Q0 := tpath σ n c u
  have hg : GoodP G s c u Q0 := hsnd c u hu hval
  have htl : tlen σ n c u ≤ n := snd_tlen hsnd hu hval
  set σ4 := σ3.tick
  obtain ⟨σ5, e5, h5, m5⟩ := mulS_exec (ctx := ctxOf G w) 625 622 0 623 σ4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [σ4, tick_nat]; rw [g3 0 (by norm_num) (by norm_num) (by norm_num), hc0, hM]
        simp only [σ3, tick_nat, setN_nat, if_neg (show (622:ℕ) ≠ 624 by norm_num), s2]; omega)
    (by simp only [σ4, tick_nat]; rw [g3 0 (by norm_num) (by norm_num) (by norm_num), hc0, hM]; omega)
  have f5 : ∀ a, a ≠ 625 → a ≠ 623 → σ5.nat a = σ4.nat a := fun a h1 h2 => m5.1 a (by omega)
  have s5 : σ5.nat 625 = slot * n := by
    rw [h5]; simp only [σ4, tick_nat]
    rw [g3 0 (by norm_num) (by norm_num) (by norm_num), hc0]
    simp only [σ3, tick_nat, setN_nat, if_neg (show (622:ℕ) ≠ 624 by norm_num), s2]
  set σ6 := (σ5.setN 632 (σ5.arr 33 (σ5.nat 622))).tick
  have e6 : Exec (ctxOf G w) (.nget 632 33 622) σ5 σ6 := .nget _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have T5 : TabSame σ σ5 := (T3.trans (TabSame.tick _)).trans (TabSame.of_MOk m5 (fun a ha => by omega))
  have s5_622 : σ5.nat 622 = slot := by
    rw [f5 622 (by norm_num) (by norm_num)]; simp only [σ4, σ3, tick_nat, setN_nat]; simp [s2]
  have s6_632 : σ6.nat 632 = tlen σ n c u := by
    simp only [σ6, tick_nat, setN_nat, if_pos rfl, s5_622]; exact T5 33 _ (by simp)
  have s6_625 : σ6.nat 625 = slot * n := by simp [σ6, s5]
  have T6 : TabSame σ σ6 := T5.trans (TabSame.setN_small (by norm_num))
  obtain ⟨σ7, e7, h7, c7⟩ := copyP_exec (ctx := ctxOf G w) σ6
    (by rw [s6_625, s6_632, hM]; omega)
  rw [s6_632, s6_625] at h7; rw [s6_632] at c7
  have fr7 : ∀ a, a < 1024 → a ∉ wrN copyP → σ7.nat a = σ6.nat a := fun a h1 h2 => frame_nat e7 h1 h2
  have T7 : TabSame σ σ7 := T6.trans (TabSame.of_exec e7 copyP_wrN (by rw [copyP_wrA]; simp))
  have fa7 : ∀ A i, A < 64 → A ≠ 32 → σ7.arr A i = σ6.arr A i := fun A i hA h =>
    frame_arr e7 hA copyP_wrN (by rw [copyP_wrA]; intro B hB; simp at hB; omega) i
  have n7 : ∀ a, a < 622 ∨ a = 630 ∨ a = 631 → σ7.nat a = σ.nat a := by
    intro a ha
    rw [fr7 a (by omega) (by simp [copyP, forLoop, wrN]; omega)]
    simp only [σ6, tick_nat, setN_nat, if_neg (show a ≠ 632 by omega)]
    rw [f5 a (by omega) (by omega)]; simp only [σ4, tick_nat]
    exact g3 a (by omega) (by omega) (by omega)
  have hsrc : SrcOK G I s mk r c u Q0 := by
    refine ⟨hg, fun P' ⟨hP, hc', hl⟩ => ?_⟩
    have := (hcov P' hP u hl).2; rw [hc'] at this; exact this
  have hc7 : ConstOK n mk σ7 := by
    refine ⟨by rw [n7 0 (by omega)]; exact hc0, by rw [n7 600 (by omega)]; exact hc600,
      by rw [n7 603 (by omega)]; exact hc603, fun i => ?_⟩
    rw [fa7 16 i (by norm_num) (by norm_num)]
    simp only [σ6, arr_def, tick_nat, setN_nat, arrAddr_eq_small (show 632 < 1024 by norm_num),
      if_false]
    rw [← arr_def, m5.arr (fun a ha => by omega)]
    simp only [σ4, σ3, σ2, arr_def, tick_nat, setN_nat, arrAddr_eq_small (show 624 < 1024 by norm_num),
      arrAddr_eq_small (show 622 < 1024 by norm_num), if_false]
    rw [← arr_def, m1.arr (fun a ha => by omega)]; exact hc16 i
  have hl7 : LevelOK G s Q0 σ7 0 [] := by
    simp only [LevelOK, List.append_nil, Nat.mul_zero, Nat.add_zero]
    have hQlen : Q0.length = tlen σ n c u := by simp [Q0, tpath]
    refine ⟨by rw [n7 630 (by omega), hσc, hg.2.2.2.2.2], ?_, fun p hp => ?_, ?_⟩
    · rw [fr7 632 (by norm_num) (by decide), s6_632, hQlen]
    · rw [hQlen] at hp
      rw [h7 p hp, T6 31 _ (by simp)]
      simp [Q0, tpath, List.getD_eq_getElem?_getD, hp, slot]
    · rw [n7 631 (by omega), hσu, hg.2.2.2.2.2]; exact hg
  obtain ⟨σ8, e8, s8, mo8, d8, a8, c8⟩ := extS_spec G w s mk r c u Q0 hsrc 3 0 (by norm_num) []
    rfl σ7 hc7 hl7 (T7.snd hsnd)
  refine ⟨σ8, .seq _ _ _ _ _ e1 (.seq _ _ _ _ _ e2 (.seq _ _ _ _ _ e3
    (.iteT _ _ _ _ _ (by simp [Cond.wf]) ct (.seq _ _ _ _ _ e5 (.seq _ _ _ _ _ e6
      (.seq _ _ _ _ _ e7 e8)))))), s8, (T7.mono I n).trans mo8, d8, ?_⟩
  have k5 : σ5.clk ≤ σ4.clk + (3 * n + 3) := by
    have := m5.2.2.2
    have e0 : σ4.nat 0 = n := by
      simp only [σ4, tick_nat]; rw [g3 0 (by norm_num) (by norm_num) (by norm_num), hc0]
    rw [e0] at this; exact this
  have k6 : σ6.clk = σ5.clk + 1 := rfl
  have k4 : σ4.clk = σ3.clk + 1 := rfl
  unfold procBodyC; omega
theorem procU_frame {ctx : Ctx} {σ σ' : HState} (h : Exec ctx procU σ σ') :
    (∀ a, a < 622 ∨ a = 629 ∨ a = 630 → σ'.nat a = σ.nat a) ∧
    (∀ A i, A < 64 → A ≠ 30 → A ≠ 31 → A ≠ 32 → A ≠ 33 → σ'.arr A i = σ.arr A i) ∧
    σ'.out = σ.out := by
  have hw : ∀ a ∈ wrN procU, a < 1024 ∧ (a = 631 ∨ (622 ≤ a ∧ a ≤ 628) ∨ a = 632 ∨
      (640 ≤ a ∧ a < 670) ∨ ScrW a) := by
    intro a ha
    simp only [procU, forLoop, wrN, List.mem_append, List.mem_cons, List.mem_nil_iff,
      or_false] at ha
    rcases ha with ha | ha | ha
    · omega
    · have := procBody_wrN a ha; unfold ScrW at this ⊢; omega
    · omega
  have hA : ∀ A ∈ wrA procU, A = 30 ∨ A = 31 ∨ A = 32 ∨ A = 33 := by
    intro A hA
    simp only [procU, forLoop, wrA, List.mem_append, List.mem_cons, List.mem_nil_iff,
      or_false, List.nil_append, List.append_nil] at hA
    exact procBody_wrA A hA
  have hne : noEmit procU := by
    simp only [procU, forLoop, noEmit, true_and, and_true]; exact procBody_noEmit
  refine ⟨fun a ha => frame_nat h (by omega) (fun hm => ?_), fun A i hA0 h1 h2 h3 h4 => ?_,
    (exec_frame h).2.2 hne⟩
  · have := (hw a hm).2; unfold ScrW at this; omega
  · apply frame_arr h hA0 (fun a ha => (hw a ha).1)
    intro B hB; rcases hA B hB with e | e | e | e <;> omega
theorem constOK_tick {n : ℕ} {mk : ℕ → ℕ} {τ : HState} (h : ConstOK n mk τ) : ConstOK n mk τ.tick := by
  obtain ⟨a, b, c, d⟩ := h
  exact ⟨by simpa using a, by simpa using b, by simpa using c, fun i => by
    simp only [arr_def, tick_nat]; rw [← arr_def]; exact d i⟩
theorem procU_spec {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (s : ℕ)
    (mk : ℕ → ℕ) (r c : ℕ) (hs : s < n) (σ : HState)
    (hc : ConstOK n mk σ) (hσc : σ.nat 630 = c) (hcb : c + 1 ≤ 2 ^ n) (hsnd : Snd G s σ)
    (hcov : CovNow G (graphInput G w) s mk r σ) :
    ∃ σ', Exec (ctxOf G w) procU σ σ' ∧ Snd G s σ' ∧ Mono (graphInput G w) n σ σ' ∧
      (∀ u, DoneS G (graphInput G w) s mk r c u σ' []) ∧ σ'.clk ≤ σ.clk + procCost n := by
  set I := graphInput G w
  have hM : (ctxOf G w).M = Mb n := rfl
  have hnM : n ≤ Mb n := le_trans (by omega) (sq_le_Mb n)
  set Bc := procBodyC n + 2
  obtain ⟨τ, e, hτ⟩ := forLoop_exec (ctx := ctxOf G w) (i := 631) (hi := 0) (body := procBody) n
    (fun j τ => τ.nat 631 = j ∧ τ.nat 0 = n ∧ ConstOK n mk τ ∧ τ.nat 630 = c ∧ Snd G s τ ∧
      Mono I n σ τ ∧ CovNow G I s mk r τ ∧ (∀ u < j, DoneS G I s mk r c u τ []) ∧
      τ.clk ≤ σ.clk + 1 + j * Bc)
    σ (by norm_num) (by norm_num) (by rw [hM]; exact hnM)
    (by
      have T0 : TabSame σ (σ.setN 631 0).tick := TabSame.setN_small (by norm_num)
      have g : ∀ a, a ≠ 631 → (σ.setN 631 0).tick.nat a = σ.nat a := fun a ha => by simp [ha]
      have ga : ∀ A i, (σ.setN 631 0).tick.arr A i = σ.arr A i :=
        fun A i => by simp only [arr_def]; exact g _ (arrAddr_ne_var (by norm_num))
      obtain ⟨hc0, hc600, hc603, hc16⟩ := hc
      refine ⟨by simp, by rw [g 0 (by omega)]; exact hc0,
        ⟨by rw [g 0 (by omega)]; exact hc0, by rw [g 600 (by omega)]; exact hc600,
          by rw [g 603 (by omega)]; exact hc603, fun i => by rw [ga]; exact hc16 i⟩,
        by rw [g 630 (by omega)]; exact hσc, T0.snd hsnd, T0.mono I n,
        CovNow.mono hs hcov (T0.mono I n), fun u hu => absurd hu (by omega), by simp⟩)
    (fun j τ h => ⟨h.1, h.2.1⟩)
    (by
      intro j hj τ ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩
      have Tt := TabSame.tick τ
      obtain ⟨τ', e', b1, b2, b3, b4⟩ := procBody_spec G w s mk r c j hs τ.tick hj
        (by simpa using k1) (constOK_tick k3) (by simpa using k4) hcb (Tt.snd k5)
        (CovNow.mono hs k7 (Tt.mono I n))
      obtain ⟨fn, fa, -⟩ := procBody_frame e'
      refine ⟨τ', e', by rw [fn 631 (by omega)]; simpa using k1, ?_⟩
      set τ'' := (τ'.setN 631 (j + 1)).tick
      have T'' : TabSame τ' τ'' := TabSame.setN_small (by norm_num)
      have g : ∀ a, a ≠ 631 → τ''.nat a = τ'.nat a := fun a ha => by simp [τ'', ha]
      have ga : ∀ A i, τ''.arr A i = τ'.arr A i :=
        fun A i => by simp only [arr_def]; exact g _ (arrAddr_ne_var (by norm_num))
      obtain ⟨hc0, hc600, hc603, hc16⟩ := k3
      have fn' : ∀ a, a < 622 ∨ a = 630 → τ''.nat a = τ.nat a := fun a ha => by
        rw [g a (by omega), fn a (by omega)]; rfl
      have M1 : Mono I n τ τ'' := ((Tt.mono I n).trans b2).trans (T''.mono I n)
      refine ⟨by simp [τ''], by rw [fn' 0 (by omega)]; exact hc0,
        ⟨by rw [fn' 0 (by omega)]; exact hc0, by rw [fn' 600 (by omega)]; exact hc600,
          by rw [fn' 603 (by omega)]; exact hc603, fun i => ?_⟩,
        by rw [fn' 630 (by omega)]; exact k4, T''.snd b1, k6.trans M1, CovNow.mono hs k7 M1,
        fun u hu => ?_, ?_⟩
      · rw [ga, fa 16 i (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        simp only [arr_def, tick_nat]; rw [← arr_def]; exact hc16 i
      · by_cases huj : u = j
        · subst huj; exact b3.mono (T''.mono I n)
        · exact (k8 u (by omega)).mono M1
      · simp only [τ'', tick_clk, setN_clk]
        have : τ.tick.clk = τ.clk + 1 := rfl
        have h2 : (j + 1) * Bc = j * Bc + Bc := by ring
        rw [h2]; omega)
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := hτ
  refine ⟨τ.tick, e, (TabSame.tick τ).snd k5, k6.trans ((TabSame.tick τ).mono I n),
    fun u => ?_, ?_⟩
  · by_cases hu : u < n
    · exact (k8 u hu).mono ((TabSame.tick τ).mono I n)
    · apply doneS_of_none
      intro P' ⟨hP, _, hl⟩
      obtain ⟨v, hg⟩ := PA.good hs hP
      have := hg.2.2.2.1 u (List.mem_of_getLast? hl); omega
  · simp only [tick_clk, procCost]
    have : n * (procBodyC n + 2) = n * Bc := rfl
    omega
end PTSP.P5

end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace PTSP.P5
open PTSP ProportionalTSP.Exact HState
open scoped Classical
theorem PA_src {n : ℕ} {G : SimpleGraph (Fin n)} {s : ℕ} {mk : ℕ → ℕ} {r : ℕ} {P : List ℕ}
    (h : PA G s mk r P) : P = [s] ∨ mk (codeL P) = 1 := by
  cases h with
  | base => exact Or.inl rfl
  | step r P B _ _ _ _ _ _ h6 => exact Or.inr h6
theorem covNext {n : ℕ} {G : SimpleGraph (Fin n)} {I : RAM.Input ℝ} {s : ℕ} {mk : ℕ → ℕ}
    {r : ℕ} {σ : HState} (hs : s < n) (hcov : CovNow G I s mk r σ)
    (hd : ∀ c, (c = 2 ^ s ∨ mk c = 1) → ∀ u, DoneS G I s mk r c u σ []) :
    CovNow G I s mk (r + 1) σ := by
  intro P hP v hv
  cases hP with
  | base => exact hcov _ (.base r) v hv
  | step _ P' B hP' h1 h2 h3 h4 h5 h6 =>
    obtain ⟨u, hg⟩ := PA.good hs hP'
    have hB : B ≠ [] := by rintro rfl; simp at h1
    have hsrc : codeL P' = 2 ^ s ∨ mk (codeL P') = 1 := by
      rcases PA_src hP' with e | e
      · left; rw [e, codeL_single]
      · right; exact e
    have hv' : B.getLast? = some v := by
      rw [List.getLast?_append] at hv
      cases hb : B.getLast? with
      | none => simp at hb; exact absurd hb hB
      | some x => rw [hb] at hv; simpa using hv
    have := hd _ hsrc u B hB (by simpa using h2) P' ⟨hP', rfl, hg.2.1⟩
    simp only [List.nil_append] at this
    exact this h3 h4 h5 h6 v hv'
def roundBody : Stmt :=
  .seq (.ncopy 630 602) (.seq procU (forLoop 611 450 (.seq (.nget 630 17 611) procU)))
theorem roundBody_frame {ctx : Ctx} {σ σ' : HState} (h : Exec ctx roundBody σ σ') :
    (∀ a, a < 611 ∨ (612 ≤ a ∧ a < 622) ∨ a = 629 → σ'.nat a = σ.nat a) ∧
    (∀ A i, A < 64 → A ≠ 30 → A ≠ 31 → A ≠ 32 → A ≠ 33 → σ'.arr A i = σ.arr A i) ∧
    σ'.out = σ.out := by
  have hw : ∀ a ∈ wrN roundBody, a < 1024 ∧ (a = 611 ∨ a = 630 ∨ a = 631 ∨
      (622 ≤ a ∧ a ≤ 628) ∨ a = 632 ∨ (640 ≤ a ∧ a < 670) ∨ ScrW a) := by
    intro a ha
    simp only [roundBody, procU, forLoop, wrN, List.mem_append, List.mem_cons, List.mem_nil_iff,
      or_false] at ha
    by_cases hm : a ∈ wrN procBody
    · have := procBody_wrN a hm; unfold ScrW at this ⊢; omega
    · simp only [hm, false_or, or_false] at ha; omega
  have hA : ∀ A ∈ wrA roundBody, A = 30 ∨ A = 31 ∨ A = 32 ∨ A = 33 := by
    intro A hA
    simp only [roundBody, procU, forLoop, wrA, List.mem_append, List.mem_cons, List.mem_nil_iff,
      or_false, List.nil_append, List.append_nil] at hA
    rcases hA with hA | hA <;> exact procBody_wrA A hA
  have hne : noEmit roundBody := by
    simp only [roundBody, procU, forLoop, noEmit, true_and, and_true]
    exact ⟨procBody_noEmit, procBody_noEmit⟩
  refine ⟨fun a ha => frame_nat h (by omega) (fun hm => ?_), fun A i hA0 h1 h2 h3 h4 => ?_,
    (exec_frame h).2.2 hne⟩
  · have := (hw a hm).2; unfold ScrW at this; omega
  · apply frame_arr h hA0 (fun a ha => (hw a ha).1)
    intro B hB; rcases hA B hB with e | e | e | e <;> omega
def roundCost (n K : ℕ) : ℕ := (K + 1) * (procCost n + 3)
theorem setN_tick_arr {σ : HState} {a v : ℕ} (ha : a < 1024) (A i : ℕ) :
    (σ.setN a v).tick.arr A i = σ.arr A i := by
  simp only [arr_def, tick_nat, setN_nat]; rw [if_neg (arrAddr_ne_var ha)]
theorem tick_arr' (σ : HState) (A i : ℕ) : σ.tick.arr A i = σ.arr A i := by
  simp only [arr_def, tick_nat]
theorem constOK_setN {n : ℕ} {mk : ℕ → ℕ} {τ : HState} {a v : ℕ} (ha : a < 1024) (h0 : a ≠ 0)
    (h1 : a ≠ 600) (h2 : a ≠ 603) (h : ConstOK n mk τ) : ConstOK n mk (τ.setN a v).tick := by
  obtain ⟨b0, b1, b2, b3⟩ := h
  exact ⟨by simpa [Ne.symm h0] using b0, by simpa [Ne.symm h1] using b1,
    by simpa [Ne.symm h2] using b2, fun i => by rw [setN_tick_arr ha]; exact b3 i⟩
theorem constOK_frame {n : ℕ} {mk : ℕ → ℕ} {τ τ' : HState}
    (hn : ∀ a, a = 0 ∨ a = 600 ∨ a = 603 → τ'.nat a = τ.nat a) (ha : ∀ i, τ'.arr 16 i = τ.arr 16 i)
    (h : ConstOK n mk τ) : ConstOK n mk τ' := by
  obtain ⟨b0, b1, b2, b3⟩ := h
  exact ⟨by rw [hn 0 (by omega)]; exact b0, by rw [hn 600 (by omega)]; exact b1,
    by rw [hn 603 (by omega)]; exact b2, fun i => by rw [ha]; exact b3 i⟩
theorem round_spec {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (s : ℕ)
    (mk : ℕ → ℕ) (r K : ℕ) (hs : s < n) (σ : HState) (hc : ConstOK n mk σ)
    (h602 : σ.nat 602 = 2 ^ s) (h450 : σ.nat 450 = K) (hK : K ≤ 2 ^ n)
    (h17 : ∀ i < K, σ.arr 17 i + 1 ≤ 2 ^ n) (hcov17 : ∀ c, mk c = 1 → ∃ i < K, σ.arr 17 i = c)
    (hsnd : Snd G s σ) (hcov : CovNow G (graphInput G w) s mk r σ) :
    ∃ σ', Exec (ctxOf G w) roundBody σ σ' ∧ Snd G s σ' ∧ Mono (graphInput G w) n σ σ' ∧
      CovNow G (graphInput G w) s mk (r + 1) σ' ∧ σ'.clk ≤ σ.clk + roundCost n K := by
  set I := graphInput G w
  have hM : (ctxOf G w).M = Mb n := rfl
  have hKM : K ≤ Mb n := le_trans hK (two_pow_le_Mb n)
  set σ1 := (σ.setN 630 (σ.nat 602)).tick
  have e1 : Exec (ctxOf G w) (.ncopy 630 602) σ σ1 := .ncopy _ _ _ (by norm_num) (by norm_num)
  have T1 : TabSame σ σ1 := TabSame.setN_small (by norm_num)
  have hc1 : ConstOK n mk σ1 := constOK_setN (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc
  have g1 : ∀ a, a ≠ 630 → σ1.nat a = σ.nat a := fun a ha => by simp [σ1, ha]
  obtain ⟨σ2, e2, s2, m2, d2, c2⟩ := procU_spec G w s mk r (2 ^ s) hs σ1 hc1
    (by simp [σ1, h602]) (by have := Nat.pow_lt_pow_right (show 1 < 2 by norm_num) hs; omega)
    (T1.snd hsnd) (CovNow.mono hs hcov (T1.mono I n))
  obtain ⟨fn2, fa2, -⟩ := procU_frame e2
  have M2 : Mono I n σ σ2 := (T1.mono I n).trans m2
  have hc2 : ConstOK n mk σ2 := constOK_frame (fun a ha => fn2 a (by omega))
    (fun i => fa2 16 i (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) hc1
  have n2 : ∀ a, a < 622 → a ≠ 611 → a ≠ 630 → σ2.nat a = σ.nat a :=
    fun a ha h1 h2 => by rw [fn2 a (by omega), g1 a h2]
  have a2 : ∀ A i, A < 64 → A ≠ 30 → A ≠ 31 → A ≠ 32 → A ≠ 33 → σ2.arr A i = σ.arr A i :=
    fun A i hA h1 h2 h3 h4 => by rw [fa2 A i hA h1 h2 h3 h4, setN_tick_arr (by norm_num)]
  set Bc := procCost n + 3
  obtain ⟨τ, e3, hτ⟩ := forLoop_exec (ctx := ctxOf G w) (i := 611) (hi := 450)
    (body := .seq (.nget 630 17 611) procU) K
    (fun j τ => τ.nat 611 = j ∧ τ.nat 450 = K ∧ ConstOK n mk τ ∧ Snd G s τ ∧ Mono I n σ τ ∧
      CovNow G I s mk r τ ∧ (∀ u, DoneS G I s mk r (2 ^ s) u τ []) ∧
      (∀ i < j, ∀ u, DoneS G I s mk r (σ.arr 17 i) u τ []) ∧ (∀ i, τ.arr 17 i = σ.arr 17 i) ∧
      τ.clk ≤ σ2.clk + 1 + j * Bc)
    σ2 (by norm_num) (by norm_num) (by rw [hM]; exact hKM)
    (by
      have T0 : TabSame σ2 (σ2.setN 611 0).tick := TabSame.setN_small (by norm_num)
      refine ⟨by simp, by simp [n2 450 (by norm_num) (by norm_num) (by norm_num), h450],
        constOK_setN (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc2,
        T0.snd s2, M2.trans (T0.mono I n), CovNow.mono hs (CovNow.mono hs hcov M2) (T0.mono I n),
        fun u => (d2 u).mono (T0.mono I n), fun i hi => absurd hi (by omega),
        fun i => by rw [setN_tick_arr (by norm_num), a2 17 i (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)], by simp⟩)
    (fun j τ h => ⟨h.1, h.2.1⟩)
    (by
      intro j hj τ ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩
      set τ1 := τ.tick
      set τ2 := (τ1.setN 630 (τ1.arr 17 (τ1.nat 611))).tick
      have e4 : Exec (ctxOf G w) (.nget 630 17 611) τ1 τ2 :=
        .nget _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
      have T2 : TabSame τ τ2 := (TabSame.tick τ).trans (TabSame.setN_small (by norm_num))
      have v2 : τ2.nat 630 = σ.arr 17 j := by
        simp only [τ2, τ1, tick_nat, setN_nat, if_pos rfl, tick_arr', k1, k9, if_true, ↓reduceIte]
      have hc3 : ConstOK n mk τ2 := constOK_setN (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (constOK_tick k3)
      obtain ⟨τ3, e5, s5, m5, d5, c5⟩ := procU_spec G w s mk r (σ.arr 17 j) hs τ2 hc3 v2
        (h17 j hj) (T2.snd k4) (CovNow.mono hs k6 (T2.mono I n))
      obtain ⟨fn5, fa5, -⟩ := procU_frame e5
      refine ⟨τ3, .seq _ _ _ _ _ e4 e5, by rw [fn5 611 (by omega)]; simpa [τ2, τ1] using k1, ?_⟩
      set τ4 := (τ3.setN 611 (j + 1)).tick
      have T4 : TabSame τ3 τ4 := TabSame.setN_small (by norm_num)
      have M4 : Mono I n τ τ4 := ((T2.mono I n).trans m5).trans (T4.mono I n)
      refine ⟨by simp [τ4], ?_, constOK_setN (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (constOK_frame (fun a ha => fn5 a (by omega)) (fun i => fa5 16 i
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) hc3),
        T4.snd s5, k5.trans M4, CovNow.mono hs k6 M4, fun u => (k7 u).mono M4,
        fun i hi u => ?_, fun i => ?_, ?_⟩
      · simp only [τ4, tick_nat, setN_nat, if_neg (show (450:ℕ) ≠ 611 by norm_num)]
        rw [fn5 450 (by omega)]; simpa [τ2, τ1] using k2
      · by_cases hij : i = j
        · subst hij; exact (d5 u).mono (T4.mono I n)
        · exact (k8 i (by omega) u).mono M4
      · rw [setN_tick_arr (by norm_num), fa5 17 i (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num), setN_tick_arr (by norm_num), tick_arr']; exact k9 i
      · simp only [τ4, tick_clk, setN_clk]
        have : τ2.clk = τ.clk + 2 := rfl
        have h2 : (j + 1) * Bc = j * Bc + Bc := by ring
        rw [h2]; omega)
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := hτ
  have Tt := TabSame.tick τ
  refine ⟨τ.tick, .seq _ _ _ _ _ e1 (.seq _ _ _ _ _ e2 e3), Tt.snd k4, k5.trans (Tt.mono I n),
    covNext hs (CovNow.mono hs k6 (Tt.mono I n)) (fun c hc u => ?_), ?_⟩
  · rcases hc with hc | hc
    · subst hc; exact (k7 u).mono (Tt.mono I n)
    · obtain ⟨i, hi, rfl⟩ := hcov17 c hc
      exact (k8 i hi u).mono (Tt.mono I n)
  · simp only [tick_clk, roundCost]
    have : σ1.clk = σ.clk + 1 := rfl
    have h2 : (K + 1) * Bc = K * Bc + Bc := by ring
    show τ.clk + 1 ≤ σ.clk + (K + 1) * Bc
    unfold procCost at c2
    rw [h2]; simp only [Bc, procCost] at k10 ⊢; omega
end PTSP.P5

end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace PTSP.P5
open PTSP ProportionalTSP.Exact HState
open scoped Classical
def dpS : Stmt := forLoop 610 0 roundBody
def dpC (n K : ℕ) : ℕ := 2 + n * (roundCost n K + 2)
theorem dp_spec {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (s : ℕ)
    (mk : ℕ → ℕ) (K : ℕ) (hs : s < n) (σ : HState) (hc : ConstOK n mk σ)
    (h602 : σ.nat 602 = 2 ^ s) (h450 : σ.nat 450 = K) (hK : K ≤ 2 ^ n)
    (h17 : ∀ i < K, σ.arr 17 i + 1 ≤ 2 ^ n) (hcov17 : ∀ c, mk c = 1 → ∃ i < K, σ.arr 17 i = c)
    (hsnd : Snd G s σ) (hcov : CovNow G (graphInput G w) s mk 0 σ) :
    ∃ σ', Exec (ctxOf G w) dpS σ σ' ∧ Snd G s σ' ∧ CovNow G (graphInput G w) s mk n σ' ∧
      (∀ a, a < 610 → σ'.nat a = σ.nat a) ∧
      (∀ A i, A < 64 → A ≠ 30 → A ≠ 31 → A ≠ 32 → A ≠ 33 → σ'.arr A i = σ.arr A i) ∧
      σ'.out = σ.out ∧ σ'.clk ≤ σ.clk + dpC n K := by
  set I := graphInput G w
  have hM : (ctxOf G w).M = Mb n := rfl
  have hnM : n ≤ Mb n := le_trans (by omega) (sq_le_Mb n)
  obtain ⟨hc0, hc600, hc603, hc16⟩ := hc
  set Bc := roundCost n K + 2
  obtain ⟨τ, e, hτ⟩ := forLoop_exec (ctx := ctxOf G w) (i := 610) (hi := 0) (body := roundBody) n
    (fun j τ => τ.nat 610 = j ∧ (∀ a, a < 610 → τ.nat a = σ.nat a) ∧
      (∀ A i, A < 64 → A ≠ 30 → A ≠ 31 → A ≠ 32 → A ≠ 33 → τ.arr A i = σ.arr A i) ∧
      τ.out = σ.out ∧ Snd G s τ ∧ CovNow G I s mk j τ ∧ τ.clk ≤ σ.clk + 1 + j * Bc)
    σ (by norm_num) (by norm_num) (by rw [hM]; exact hnM)
    (by
      have T0 : TabSame σ (σ.setN 610 0).tick := TabSame.setN_small (by norm_num)
      exact ⟨by simp, fun a ha => by simp [show a ≠ 610 by omega],
        fun A i _ _ _ _ _ => setN_tick_arr (by norm_num) A i, by simp, T0.snd hsnd,
        CovNow.mono hs hcov (T0.mono I n), by simp⟩)
    (fun j τ h => ⟨h.1, by rw [h.2.1 0 (by omega), hc0]⟩)
    (by
      intro j hj τ ⟨k1, k2, k3, k4, k5, k6, k7⟩
      have Tt := TabSame.tick τ
      have kn : ∀ a, a < 610 → τ.tick.nat a = σ.nat a := fun a ha => by simpa using k2 a ha
      have ka : ∀ A i, A < 64 → A ≠ 30 → A ≠ 31 → A ≠ 32 → A ≠ 33 → τ.tick.arr A i = σ.arr A i :=
        fun A i h0 h1 h2 h3 h4 => by rw [tick_arr']; exact k3 A i h0 h1 h2 h3 h4
      obtain ⟨τ', e', s', m', c', cl'⟩ := round_spec G w s mk j K hs τ.tick
        ⟨by rw [kn 0 (by omega), hc0], by rw [kn 600 (by omega), hc600],
          by rw [kn 603 (by omega), hc603], fun i => by
            rw [ka 16 i (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
            exact hc16 i⟩
        (by rw [kn 602 (by omega), h602]) (by rw [kn 450 (by omega), h450]) hK
        (fun i hi => by
          rw [ka 17 i (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
          exact h17 i hi)
        (fun c hc => by
          obtain ⟨i, hi, hic⟩ := hcov17 c hc
          exact ⟨i, hi, by rw [ka 17 i (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num)]; exact hic⟩)
        (Tt.snd k5) (CovNow.mono hs k6 (Tt.mono I n))
      obtain ⟨fn, fa, fo⟩ := roundBody_frame e'
      refine ⟨τ', e', by rw [fn 610 (by omega)]; simpa using k1, ?_⟩
      set τ'' := (τ'.setN 610 (j + 1)).tick
      have T'' : TabSame τ' τ'' := TabSame.setN_small (by norm_num)
      refine ⟨by simp [τ''], fun a ha => ?_, fun A i h0 h1 h2 h3 h4 => ?_, ?_, T''.snd s',
        CovNow.mono hs c' (T''.mono I n), ?_⟩
      · simp only [τ'', tick_nat, setN_nat, if_neg (show a ≠ 610 by omega)]
        rw [fn a (by omega)]; exact kn a ha
      · rw [setN_tick_arr (by norm_num), fa A i h0 h1 h2 h3 h4]; exact ka A i h0 h1 h2 h3 h4
      · simp only [τ'', tick_out, setN_out]; rw [fo]; simpa using k4
      · simp only [τ'', tick_clk, setN_clk]
        simp only [tick_clk] at cl'
        have h2 : (j + 1) * Bc = j * Bc + Bc := by ring
        rw [h2]; omega)
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := hτ
  refine ⟨τ.tick, e, (TabSame.tick τ).snd k5, CovNow.mono hs k6 ((TabSame.tick τ).mono I n),
    fun a ha => by simpa using k2 a ha, fun A i h0 h1 h2 h3 h4 => by
      rw [tick_arr']; exact k3 A i h0 h1 h2 h3 h4, by simpa using k4, ?_⟩
  simp only [tick_clk, dpC]
  have : n * (roundCost n K + 2) = n * Bc := rfl
  omega
end PTSP.P5

end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace PTSP.P5
open PTSP ProportionalTSP.Exact HState
open scoped Classical
def upd : Stmt := .seq (.rcopy 720 721) (.seq (.ncopy 706 700) (.nconst 705 1))
def cand : Stmt :=
  .seq (mulS 780 701 0 704) (.seq (.nget 781 33 701) (.seq (costArr 31) (.seq (wS 711 700 601)
    (.seq (.radd 721 710 711) (.ite (.nle 705 600) upd (.ite (.rlt 721 720) upd .skip))))))
def finBody : Stmt :=
  .seq (mulS 701 605 0 704) (.seq (.nadd 701 701 700) (.seq (.nget 702 30 701)
    (.seq (adjS 703 700 601) (.ite (.nle 603 702) (.ite (.nle 603 703) cand .skip) .skip))))
def finLoop : Stmt := forLoop 700 0 finBody
def Sel {n : ℕ} (G : SimpleGraph (Fin n)) (I : RAM.Input ℝ) (s full : ℕ) (T : HState) (j : ℕ)
    (τ : HState) : Prop :=
  (τ.nat 705 = 0 ∧ ∀ v < j, ¬ (tval T n full v ≠ 0 ∧ nAdj G v s)) ∨
  (τ.nat 705 = 1 ∧ τ.nat 706 < j ∧ tval T n full (τ.nat 706) ≠ 0 ∧ nAdj G (τ.nat 706) s ∧
    τ.reg 720 = costP I T n full (τ.nat 706) + wv I n (τ.nat 706) s ∧
    ∀ v < j, tval T n full v ≠ 0 → nAdj G v s → τ.reg 720 ≤ costP I T n full v + wv I n v s)
theorem upd_exec {ctx : Ctx} (τ : HState) (h1 : 1 ≤ ctx.M) :
    ∃ τ', Exec ctx upd τ τ' ∧ τ'.nat 705 = 1 ∧ τ'.nat 706 = τ.nat 700 ∧ τ'.reg 720 = τ.reg 721 ∧
      (∀ a, a ≠ 705 → a ≠ 706 → τ'.nat a = τ.nat a) ∧ τ'.clk = τ.clk + 3 := by
  refine ⟨_, .seq _ _ _ _ _ (.rcopy _ 720 721 (by norm_num) (by norm_num))
    (.seq _ _ _ _ _ (.ncopy _ 706 700 (by norm_num) (by norm_num)) (.nconst _ 705 1 (by norm_num) h1)),
    by simp, by simp, by simp, fun a h1 h2 => by simp [h1, h2], by simp⟩
def candC (n : ℕ) : ℕ := 3 * (n * n) + 18 * n + 20
theorem sel_step {n : ℕ} {G : SimpleGraph (Fin n)} {I : RAM.Input ℝ} {s full : ℕ} {T τ τ' : HState}
    {j : ℕ} (h : Sel G I s full T j τ) (hv : ¬ (tval T n full j ≠ 0 ∧ nAdj G j s))
    (h705 : τ'.nat 705 = τ.nat 705) (h706 : τ'.nat 706 = τ.nat 706) (h720 : τ'.reg 720 = τ.reg 720) :
    Sel G I s full T (j + 1) τ' := by
  rcases h with ⟨a1, a2⟩ | ⟨a1, a2, a3, a4, a5, a6⟩
  · left; refine ⟨by rw [h705, a1], fun v hv' => ?_⟩
    by_cases e : v = j
    · subst e; exact hv
    · exact a2 v (by omega)
  · right
    rw [h705, h706, h720]
    refine ⟨a1, by omega, a3, a4, a5, fun v hv' h1 h2 => ?_⟩
    by_cases e : v = j
    · subst e; exact absurd ⟨h1, h2⟩ hv
    · exact a6 v (by omega) h1 h2
set_option maxHeartbeats 2000000 in
theorem cand_spec {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (s full j : ℕ)
    (T τ : HState) (hn : τ.nat 0 = n) (h600 : τ.nat 600 = 0) (hj : j < n) (hτj : τ.nat 700 = j)
    (hs : s < n) (hτs : τ.nat 601 = s) (hfull : full + 1 ≤ 2 ^ n) (h701 : τ.nat 701 = full * n + j)
    (hsnd : Snd G s τ) (hT : TabSame T τ) (hv : tval τ n full j ≠ 0) (ha : nAdj G j s)
    (hsel : Sel G (graphInput G w) s full T j τ) :
    ∃ τ', Exec (ctxOf G w) cand τ τ' ∧ Sel G (graphInput G w) s full T (j + 1) τ' ∧
      τ'.clk ≤ τ.clk + candC n := by
  set I := graphInput G w
  have hM : (ctxOf G w).M = Mb n := rfl
  have hW : (ctxOf G w).W = Wb n := rfl
  have hI : (ctxOf G w).I = I := rfl
  have hsb := slot_bound hfull hj
  have hsqM := sq_le_Mb n
  set slot := full * n + j
  have hL := snd_tlen hsnd hj hv
  have hg := hsnd full j hj hv
  obtain ⟨σ6, e6, h6, m6⟩ := mulS_exec (ctx := ctxOf G w) 780 701 0 704 τ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [h701, hn, hM]; omega) (by rw [hn, hM]; omega)
  rw [h701, hn] at h6
  have f6 : ∀ a, a ≠ 780 → a ≠ 704 → σ6.nat a = τ.nat a := fun a h1 h2 => m6.1 a (by omega)
  set σ7 := (σ6.setN 781 (σ6.arr 33 (σ6.nat 701))).tick
  have e7 : Exec (ctxOf G w) (.nget 781 33 701) σ6 σ7 :=
    .nget _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have s7_781 : σ7.nat 781 = tlen τ n full j := by
    simp only [σ7, tick_nat, setN_nat, if_pos rfl]
    rw [f6 701 (by norm_num) (by norm_num), h701, m6.arr (fun a ha => by omega)]; rfl
  have s7_780 : σ7.nat 780 = slot * n := by simp [σ7, h6]
  have f7 : ∀ a, a ≠ 780 → a ≠ 704 → a ≠ 781 → σ7.nat a = τ.nat a := fun a h1 h2 h3 => by
    simp only [σ7, tick_nat, setN_nat, if_neg h3]; exact f6 a h1 h2
  have a7 : ∀ A i, A < 64 → σ7.arr A i = τ.arr A i := fun A i hA => by
    simp only [σ7, arr_def, tick_nat, setN_nat, arrAddr_eq_small (show 781 < 1024 by norm_num),
      if_false]
    rw [← arr_def, m6.arr (fun a ha => by omega)]; rfl
  obtain ⟨σ8, e8, r8, w8, m8⟩ := costArr_exec (ctx := ctxOf G w) 31 (by norm_num) σ7 n
    (by rw [f7 0 (by norm_num) (by norm_num) (by norm_num), hn])
    (by
      intro p hp
      rw [s7_781] at hp
      rw [s7_780, a7 31 _ (by norm_num)]
      exact hg.2.2.2.1 _ (by simp only [tpath, List.mem_map, List.mem_range]; exact ⟨p, hp, rfl⟩))
    (by rw [s7_780, s7_781, hM]; omega) (by rw [hM]; omega) (by rw [s7_781, hW]; unfold Wb; omega)
    (by rw [hW]; unfold Wb; omega) (by rw [hM]; omega)
  have r8' : σ8.reg 710 = costP I T n full j := by
    rw [r8, hI]
    unfold costP tpath
    rw [← hT.len n full j, ← s7_781]
    exact congrArg (costL I n) (List.map_congr_left (fun p _ => by
      rw [s7_780, a7 31 _ (by norm_num), hT 31 _ (by simp)]))
  rw [s7_781] at w8
  have f8 : ∀ a, a < 742 ∨ (743 < a ∧ a < 782) ∨ 786 < a → σ8.nat a = σ7.nat a := fun a ha =>
    m8.1 a (by unfold costW; omega)
  obtain ⟨σ9, e9, r9, w9, m9⟩ := wS_exec (ctx := ctxOf G w) 711 700 601 σ8 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [f8 700 (by omega), f8 601 (by omega), f8 0 (by omega),
      f7 700 (by norm_num) (by norm_num) (by norm_num), f7 601 (by norm_num) (by norm_num) (by norm_num),
      f7 0 (by norm_num) (by norm_num) (by norm_num), hτj, hτs, hn, hM]; nlinarith)
    (by rw [f8 0 (by omega), f7 0 (by norm_num) (by norm_num) (by norm_num), hn, hM]; omega)
    (by rw [hW]; unfold Wb; omega)
  rw [f8 700 (by omega), f8 601 (by omega), f8 0 (by omega),
      f7 700 (by norm_num) (by norm_num) (by norm_num), f7 601 (by norm_num) (by norm_num) (by norm_num),
      f7 0 (by norm_num) (by norm_num) (by norm_num), hτj, hτs, hn, hI] at r9
  have r9' : σ9.reg 711 = wv I n j s := r9
  have g9 : ∀ a, a ≠ 742 → a ≠ 743 → σ9.nat a = σ8.nat a := fun a h1 h2 => m9.1 a (by omega)
  have r9_710 : σ9.reg 710 = costP I T n full j := by rw [(m9.2.1 710 (by omega)).1, r8']
  have w9_710 : σ9.wt 710 = tlen τ n full j - 1 := by rw [(m9.2.1 710 (by omega)).2, w8]
  set σ10 := (σ9.setR 721 (σ9.reg 710 + σ9.reg 711) (σ9.wt 710 + σ9.wt 711)).tick
  have e10 : Exec (ctxOf G w) (.radd 721 710 711) σ9 σ10 :=
    .radd _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by rw [w9_710, w9, hW]; unfold Wb; omega)
  have r10 : σ10.reg 721 = costP I T n full j + wv I n j s := by
    simp [σ10, r9_710, r9']
  have n10 : ∀ a, a = 0 ∨ a = 600 ∨ a = 700 ∨ a = 705 ∨ a = 706 → σ10.nat a = τ.nat a := by
    intro a ha
    simp only [σ10, tick_nat, setR_nat]
    rw [g9 a (by omega) (by omega), f8 a (by omega), f7 a (by omega) (by omega) (by omega)]
  have r10_720 : σ10.reg 720 = τ.reg 720 := by
    simp only [σ10, tick_reg, setR_reg, if_neg (show (720:ℕ) ≠ 721 by norm_num)]
    rw [(m9.2.1 720 (by omega)).1, (m8.2.1 720 (by unfold costRW; omega)).1]
    simp only [σ7, tick_reg, setN_reg]; exact (m6.2.1 720 (by simp)).1
  have c10 : σ10.clk ≤ τ.clk + 3 * (n * n) + 18 * n + 14 := by
    have k6 := m6.2.2.2; have k8 := m8.2.2.2; have k9 := m9.2.2.2
    rw [s7_781] at k8
    rw [f8 0 (by omega), f7 0 (by norm_num) (by norm_num) (by norm_num), hn] at k9
    rw [hn] at k6
    have := costArr_bound n _ hL
    have : σ7.clk = σ6.clk + 1 := rfl
    have : σ10.clk = σ9.clk + 1 := rfl
    omega
  have pre : ∀ τf, Exec (ctxOf G w) (.ite (.nle 705 600) upd (.ite (.rlt 721 720) upd .skip)) σ10 τf →
      Exec (ctxOf G w) cand τ τf := fun τf h =>
    .seq _ _ _ _ _ e6 (.seq _ _ _ _ _ e7 (.seq _ _ _ _ _ e8 (.seq _ _ _ _ _ e9 (.seq _ _ _ _ _ e10 h))))
  have h1M : 1 ≤ (ctxOf G w).M := by rw [hM]; omega
  have hval : tval T n full j ≠ 0 := by rw [← hT.val]; exact hv
  rcases hsel with ⟨a1, a2⟩ | ⟨a1, a2, a3, a4, a5, a6⟩
  · 
    have ct : (Cond.nle 705 600).eval σ10 := by
      simp only [Cond.eval, n10 705 (by omega), n10 600 (by omega), a1, h600]; omega
    obtain ⟨τ', eu, u1, u2, u3, u4, u5⟩ := upd_exec σ10.tick h1M
    refine ⟨τ', pre _ (.iteT _ _ _ _ _ (by simp [Cond.wf]) ct eu), Or.inr ?_, ?_⟩
    · simp only [tick_nat, tick_reg] at u2 u3
      rw [u2, n10 700 (by omega), hτj, u3, r10]
      refine ⟨u1, by omega, hval, ha, rfl, fun v hv' h1 h2 => ?_⟩
      by_cases e : v = j
      · subst e; exact le_rfl
      · exact absurd ⟨h1, h2⟩ (a2 v (by omega))
    · simp only [u5, tick_clk]; unfold candC; omega
  · have cf : ¬ (Cond.nle 705 600).eval σ10 := by
      simp only [Cond.eval, n10 705 (by omega), n10 600 (by omega), a1, h600]; omega
    by_cases hlt : σ10.reg 721 < σ10.reg 720
    · have ct : (Cond.rlt 721 720).eval σ10.tick := by simpa [Cond.eval] using hlt
      obtain ⟨τ', eu, u1, u2, u3, u4, u5⟩ := upd_exec σ10.tick.tick h1M
      refine ⟨τ', pre _ (.iteF _ _ _ _ _ (by simp [Cond.wf]) cf
        (.iteT _ _ _ _ _ (by simp [Cond.wf]) ct eu)), Or.inr ?_, ?_⟩
      · simp only [tick_nat, tick_reg] at u2 u3
        rw [u2, n10 700 (by omega), hτj, u3, r10]
        rw [r10, r10_720, a5] at hlt
        refine ⟨u1, by omega, hval, ha, rfl, fun v hv' h1 h2 => ?_⟩
        by_cases e : v = j
        · subst e; exact le_rfl
        · have := a6 v (by omega) h1 h2; rw [a5] at this; linarith
      · simp only [u5, tick_clk]; unfold candC; omega
    · have cf2 : ¬ (Cond.rlt 721 720).eval σ10.tick := by simpa [Cond.eval] using hlt
      refine ⟨σ10.tick.tick, pre _ (.iteF _ _ _ _ _ (by simp [Cond.wf]) cf
        (.iteF _ _ _ _ _ (by simp [Cond.wf]) cf2 (.skip _))), Or.inr ?_, ?_⟩
      · simp only [tick_nat, tick_reg]
        rw [n10 705 (by omega), n10 706 (by omega), r10_720]
        rw [r10, r10_720] at hlt
        refine ⟨a1, by omega, a3, a4, a5, fun v hv' h1 h2 => ?_⟩
        by_cases e : v = j
        · subst e; linarith
        · exact a6 v (by omega) h1 h2
      · simp only [tick_clk]; unfold candC; omega
end PTSP.P5

end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace PTSP.P5
open PTSP ProportionalTSP.Exact HState
open scoped Classical
theorem finBody_wrN : ∀ a ∈ wrN finBody, 700 < a ∧ a < 1024 := by
  intro a ha
  simp only [finBody, cand, upd, mulS, adjS, costArr, wS, forLoop, wrN, List.mem_append,
    List.mem_cons, List.mem_nil_iff, List.nil_append, or_false] at ha
  omega
theorem finBody_wrA : wrA finBody = [] := by
  simp [finBody, cand, upd, mulS, adjS, costArr, wS, forLoop, wrA]
theorem finBody_noEmit : noEmit finBody := by
  simp [finBody, cand, upd, mulS, adjS, costArr, wS, forLoop, noEmit]
theorem finBody_frame {ctx : Ctx} {σ σ' : HState} (h : Exec ctx finBody σ σ') :
    (∀ a, a ≤ 700 → σ'.nat a = σ.nat a) ∧ (∀ A i, A < 64 → σ'.arr A i = σ.arr A i) ∧
    σ'.out = σ.out := by
  refine ⟨fun a ha => frame_nat h (by omega) (fun hm => by have := finBody_wrN a hm; omega),
    fun A i hA => frame_arr h hA (fun a ha => (finBody_wrN a ha).2) (by rw [finBody_wrA]; simp) i,
    (exec_frame h).2.2 finBody_noEmit⟩
def finBodyC (n : ℕ) : ℕ := 6 * n + 13 + candC n
set_option maxHeartbeats 2000000 in
theorem finBody_spec {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (s full j : ℕ)
    (T σ : HState) (hn : σ.nat 0 = n) (h600 : σ.nat 600 = 0) (h603 : σ.nat 603 = 1)
    (hj : j < n) (hσj : σ.nat 700 = j) (hs : s < n) (hσs : σ.nat 601 = s)
    (hfull : full + 1 ≤ 2 ^ n) (h605 : σ.nat 605 = full)
    (hsnd : Snd G s σ) (hT : TabSame T σ) (hsel : Sel G (graphInput G w) s full T j σ) :
    ∃ σ', Exec (ctxOf G w) finBody σ σ' ∧ Sel G (graphInput G w) s full T (j + 1) σ' ∧
      σ'.clk ≤ σ.clk + finBodyC n := by
  set I := graphInput G w
  have hM : (ctxOf G w).M = Mb n := rfl
  have hI : (ctxOf G w).I = I := rfl
  have hsb := slot_bound hfull hj
  have hsqM := sq_le_Mb n
  set slot := full * n + j
  have hslM : slot ≤ Mb n := by
    have : slot ≤ slot * n := Nat.le_mul_of_pos_right _ (by omega)
    omega
  obtain ⟨σ1, e1, h1, m1⟩ := mulS_exec (ctx := ctxOf G w) 701 605 0 704 σ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [h605, hn, hM]; exact le_trans (Nat.le_add_right _ _) hslM) (by rw [hn, hM]; omega)
  rw [h605, hn] at h1
  have f1 : ∀ a, a ≠ 701 → a ≠ 704 → σ1.nat a = σ.nat a := fun a h1 h2 => m1.1 a (by omega)
  set σ2 := (σ1.setN 701 (σ1.nat 701 + σ1.nat 700)).tick
  have e2 : Exec (ctxOf G w) (.nadd 701 701 700) σ1 σ2 :=
    .nadd _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by rw [h1, f1 700 (by norm_num) (by norm_num), hσj, hM]; exact hslM)
  have s2 : σ2.nat 701 = slot := by
    simp only [σ2, tick_nat, setN_nat, if_pos rfl]
    rw [h1, f1 700 (by norm_num) (by norm_num), hσj]; simp [slot]
  set σ3 := (σ2.setN 702 (σ2.arr 30 (σ2.nat 701))).tick
  have e3 : Exec (ctxOf G w) (.nget 702 30 701) σ2 σ3 :=
    .nget _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have g3 : ∀ a, a ≠ 701 → a ≠ 702 → a ≠ 704 → σ3.nat a = σ.nat a := by
    intro a h1 h2 h3; simp only [σ3, σ2, tick_nat, setN_nat, if_neg h2, if_neg h1]; exact f1 a h1 h3
  have s3 : σ3.nat 702 = tval σ n full j := by
    simp only [σ3, tick_nat, setN_nat, if_pos rfl, s2]
    simp only [σ2, arr_def, tick_nat, setN_nat, arrAddr_eq_small (show 701 < 1024 by norm_num),
      if_false]
    rw [← arr_def, m1.arr (fun a ha => by omega)]; rfl
  obtain ⟨σ4, e4, b4, m4⟩ := adjS_exec (ctx := ctxOf G w) 703 700 601 σ3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [g3 700 (by norm_num) (by norm_num) (by norm_num), g3 0 (by norm_num) (by norm_num)
      (by norm_num), g3 601 (by norm_num) (by norm_num) (by norm_num), hσj, hn, hσs, hM]; nlinarith)
    (by rw [g3 0 (by norm_num) (by norm_num) (by norm_num), hn, hM]; omega)
    (fun q => le_trans (gi_nat_le G w q) (by rw [hM]; omega))
  rw [g3 700 (by norm_num) (by norm_num) (by norm_num), g3 0 (by norm_num) (by norm_num)
      (by norm_num), g3 601 (by norm_num) (by norm_num) (by norm_num), hσj, hn, hσs, hI,
      gi_nat G w j s hj hs] at b4
  have f4 : ∀ a, a ≠ 703 → a ≠ 740 → a ≠ 741 → σ4.nat a = σ3.nat a := fun a h1 h2 h3 => m4.1 a (by omega)
  have T4 : TabSame σ σ4 := (TabSame.of_MOk m1 (fun a ha => by omega)).trans
    ((TabSame.setN_small (by norm_num)).trans ((TabSame.setN_small (by norm_num)).trans
    (TabSame.of_MOk m4 (fun a ha => by omega))))
  have n4 : ∀ a, a = 0 ∨ a = 600 ∨ a = 601 ∨ a = 603 ∨ a = 700 ∨ a = 705 ∨ a = 706 →
      σ4.nat a = σ.nat a := fun a ha => by
    rw [f4 a (by omega) (by omega) (by omega), g3 a (by omega) (by omega) (by omega)]
  have r4 : σ4.reg 720 = σ.reg 720 := by
    rw [(m4.2.1 720 (by simp)).1]
    simp only [σ3, σ2, tick_reg, setN_reg]; exact (m1.2.1 720 (by simp)).1
  have c4 : σ4.clk ≤ σ.clk + 6 * n + 11 := by
    have k1 := m1.2.2.2; have k4 := m4.2.2.2
    rw [hn] at k1; rw [g3 0 (by norm_num) (by norm_num) (by norm_num), hn] at k4
    have : σ3.clk = σ1.clk + 2 := rfl
    omega
  have s4_702 : σ4.nat 702 = tval σ n full j := by
    rw [f4 702 (by norm_num) (by norm_num) (by norm_num), s3]
  have s4_603 : σ4.nat 603 = 1 := by rw [n4 603 (by omega), h603]
  have pre : ∀ τf, Exec (ctxOf G w) (.ite (.nle 603 702) (.ite (.nle 603 703) cand .skip) .skip) σ4 τf →
      Exec (ctxOf G w) finBody σ τf := fun τf h =>
    .seq _ _ _ _ _ e1 (.seq _ _ _ _ _ e2 (.seq _ _ _ _ _ e3 (.seq _ _ _ _ _ e4 h)))
  by_cases hv : tval σ n full j ≠ 0
  · have ct : (Cond.nle 603 702).eval σ4 := by
      simp only [Cond.eval, s4_702, s4_603]; omega
    by_cases ha : nAdj G j s
    · have ct2 : (Cond.nle 603 703).eval σ4.tick := by
        simp only [Cond.eval, tick_nat, b4, s4_603, if_pos ha]; exact le_rfl
      have T5 : TabSame T σ4.tick.tick := (hT.trans T4).trans ((TabSame.tick _).trans (TabSame.tick _))
      obtain ⟨τ', e', s', c'⟩ := cand_spec G w s full j T σ4.tick.tick
        (by simp only [tick_nat]; rw [n4 0 (by omega), hn])
        (by simp only [tick_nat]; rw [n4 600 (by omega), h600]) hj
        (by simp only [tick_nat]; rw [n4 700 (by omega), hσj]) hs
        (by simp only [tick_nat]; rw [n4 601 (by omega), hσs]) hfull
        (by simp only [tick_nat]; rw [f4 701 (by norm_num) (by norm_num) (by norm_num)]; simp only [σ3, tick_nat, setN_nat, if_neg (show (701:ℕ) ≠ 702 by norm_num)]; exact s2)
        ((T4.trans ((TabSame.tick _).trans (TabSame.tick _))).snd hsnd) T5
        (by rw [(T4.trans ((TabSame.tick _).trans (TabSame.tick _))).val]; exact hv) ha
        (by
          rcases hsel with ⟨a1, a2⟩ | ⟨a1, a2, a3, a4, a5, a6⟩
          · left; simp only [tick_nat]; rw [n4 705 (by omega)]; exact ⟨a1, a2⟩
          · right; simp only [tick_nat, tick_reg]; rw [n4 705 (by omega), n4 706 (by omega), r4]
            exact ⟨a1, a2, a3, a4, a5, a6⟩)
      refine ⟨τ', pre _ (.iteT _ _ _ _ _ (by simp [Cond.wf]) ct
        (.iteT _ _ _ _ _ (by simp [Cond.wf]) ct2 e')), s', ?_⟩
      simp only [tick_clk] at c'; unfold finBodyC; omega
    · have cf2 : ¬ (Cond.nle 603 703).eval σ4.tick := by
        simp only [Cond.eval, tick_nat, b4, s4_603, if_neg ha]; omega
      refine ⟨σ4.tick.tick, pre _ (.iteT _ _ _ _ _ (by simp [Cond.wf]) ct
        (.iteF _ _ _ _ _ (by simp [Cond.wf]) cf2 (.skip _))),
        sel_step hsel (fun h => ha h.2) (by simp only [tick_nat]; rw [n4 705 (by omega)])
          (by simp only [tick_nat]; rw [n4 706 (by omega)]) (by simp only [tick_reg]; exact r4), ?_⟩
      simp only [tick_clk]; unfold finBodyC; omega
  · have cf : ¬ (Cond.nle 603 702).eval σ4 := by
      simp only [Cond.eval, s4_702, s4_603]; omega
    refine ⟨σ4.tick, pre _ (.iteF _ _ _ _ _ (by simp [Cond.wf]) cf (.skip _)),
      sel_step hsel (fun h => hv (by rw [hT.val]; exact h.1)) (by simp only [tick_nat]; rw [n4 705 (by omega)])
        (by simp only [tick_nat]; rw [n4 706 (by omega)]) (by simp only [tick_reg]; exact r4), ?_⟩
    simp only [tick_clk]; unfold finBodyC; omega
end PTSP.P5

end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace PTSP.P5
open PTSP ProportionalTSP.Exact HState
open scoped Classical
def selS : Stmt := .seq (.nconst 705 0) finLoop
def selC (n : ℕ) : ℕ := 3 + n * (finBodyC n + 2)
theorem selS_spec {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (s full : ℕ)
    (σ : HState) (hn : σ.nat 0 = n) (h600 : σ.nat 600 = 0) (h603 : σ.nat 603 = 1)
    (hs : s < n) (hσs : σ.nat 601 = s) (hfull : full + 1 ≤ 2 ^ n) (h605 : σ.nat 605 = full)
    (hsnd : Snd G s σ) :
    ∃ σ', Exec (ctxOf G w) selS σ σ' ∧ Sel G (graphInput G w) s full σ n σ' ∧
      (∀ a, a < 700 → σ'.nat a = σ.nat a) ∧ (∀ A i, A < 64 → σ'.arr A i = σ.arr A i) ∧
      σ'.out = σ.out ∧ σ'.clk ≤ σ.clk + selC n := by
  set I := graphInput G w
  have hM : (ctxOf G w).M = Mb n := rfl
  have hnM : n ≤ Mb n := le_trans (by omega) (sq_le_Mb n)
  set σ0 := (σ.setN 705 0).tick
  have e0 : Exec (ctxOf G w) (.nconst 705 0) σ σ0 := .nconst _ _ _ (by norm_num) (Nat.zero_le _)
  set Bc := finBodyC n + 2
  obtain ⟨τ, e, hτ⟩ := forLoop_exec (ctx := ctxOf G w) (i := 700) (hi := 0) (body := finBody) n
    (fun j τ => τ.nat 700 = j ∧ (∀ a, a < 700 → τ.nat a = σ.nat a) ∧
      (∀ A i, A < 64 → τ.arr A i = σ.arr A i) ∧ τ.out = σ.out ∧ Sel G I s full σ j τ ∧
      τ.clk ≤ σ.clk + 2 + j * Bc)
    σ0 (by norm_num) (by norm_num) (by rw [hM]; exact hnM)
    (by
      refine ⟨by simp, fun a ha => by simp [σ0, show a ≠ 700 by omega, show a ≠ 705 by omega],
        fun A i hA => by rw [setN_tick_arr (by norm_num), setN_tick_arr (by norm_num)], by simp [σ0],
        Or.inl ⟨by simp [σ0], fun v hv => absurd hv (by omega)⟩, by simp [σ0]⟩)
    (fun j τ h => ⟨h.1, by rw [h.2.1 0 (by omega), hn]⟩)
    (by
      intro j hj τ ⟨k1, k2, k3, k4, k5, k6⟩
      have T : TabSame σ τ.tick := fun A i _ => by rw [tick_arr']; exact k3 A i (by omega)
      obtain ⟨τ', e', s', c'⟩ := finBody_spec G w s full j σ τ.tick
        (by simp only [tick_nat]; rw [k2 0 (by omega), hn])
        (by simp only [tick_nat]; rw [k2 600 (by omega), h600])
        (by simp only [tick_nat]; rw [k2 603 (by omega), h603]) hj (by simpa using k1) hs
        (by simp only [tick_nat]; rw [k2 601 (by omega), hσs]) hfull
        (by simp only [tick_nat]; rw [k2 605 (by omega), h605]) (T.snd hsnd) T
        (by
          rcases k5 with ⟨a1, a2⟩ | ⟨a1, a2, a3, a4, a5, a6⟩
          · left; simp only [tick_nat]; exact ⟨a1, a2⟩
          · right; simp only [tick_nat, tick_reg]; exact ⟨a1, a2, a3, a4, a5, a6⟩)
      obtain ⟨fn, fa, fo⟩ := finBody_frame e'
      refine ⟨τ', e', by rw [fn 700 le_rfl]; simpa using k1, ?_⟩
      set τ'' := (τ'.setN 700 (j + 1)).tick
      refine ⟨by simp [τ''], fun a ha => ?_, fun A i hA => ?_, ?_, ?_, ?_⟩
      · simp only [τ'', tick_nat, setN_nat, if_neg (show a ≠ 700 by omega)]
        rw [fn a (by omega)]; simpa using k2 a ha
      · rw [setN_tick_arr (by norm_num), fa A i hA, tick_arr']; exact k3 A i hA
      · simp only [τ'', tick_out, setN_out]; rw [fo]; simpa using k4
      · rcases s' with ⟨a1, a2⟩ | ⟨a1, a2, a3, a4, a5, a6⟩
        · left; simp only [τ'', tick_nat, setN_nat, if_neg (show (705:ℕ) ≠ 700 by norm_num)]
          exact ⟨a1, a2⟩
        · right
          simp only [τ'', tick_nat, setN_nat, tick_reg, setN_reg,
            if_neg (show (705:ℕ) ≠ 700 by norm_num), if_neg (show (706:ℕ) ≠ 700 by norm_num)]
          exact ⟨a1, a2, a3, a4, a5, a6⟩
      · simp only [τ'', tick_clk, setN_clk]
        simp only [tick_clk] at c'
        have h2 : (j + 1) * Bc = j * Bc + Bc := by ring
        rw [h2]; omega)
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hτ
  refine ⟨τ.tick, .seq _ _ _ _ _ e0 e, ?_, fun a ha => by simpa using k2 a ha,
    fun A i hA => by rw [tick_arr']; exact k3 A i hA, by simpa using k4, ?_⟩
  · rcases k5 with ⟨a1, a2⟩ | ⟨a1, a2, a3, a4, a5, a6⟩
    · left; simp only [tick_nat]; exact ⟨a1, a2⟩
    · right; simp only [tick_nat, tick_reg]; exact ⟨a1, a2, a3, a4, a5, a6⟩
  · simp only [tick_clk, selC]
    have : n * (finBodyC n + 2) = n * Bc := rfl
    omega
def outT : Stmt :=
  .seq (.emit 603) (.seq (mulS 701 605 0 704) (.seq (.nadd 701 701 706) (.seq (mulS 708 701 0 704)
    (.seq (.nget 709 33 701) emitL))))
def outS : Stmt := .ite (.nle 603 705) outT (.emit 600)
def outC (n : ℕ) : ℕ := 11 * n + 13
set_option maxHeartbeats 1000000 in
theorem outS_spec {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (s full : ℕ)
    (T τ : HState) (hn : τ.nat 0 = n) (h600 : τ.nat 600 = 0) (h603 : τ.nat 603 = 1)
    (hfull : full + 1 ≤ 2 ^ n) (h605 : τ.nat 605 = full) (hsnd : Snd G s T) (hT : TabSame T τ)
    (hsel : Sel G (graphInput G w) s full T n τ) :
    ∃ τ', Exec (ctxOf G w) outS τ τ' ∧ ∃ ans : List ℕ, τ'.out = ans.reverse ++ τ.out ∧
      ((ans = [0] ∧ ∀ v < n, ¬ (tval T n full v ≠ 0 ∧ nAdj G v s)) ∨
       (∃ b, b < n ∧ ans = 1 :: tpath T n full b ∧ tval T n full b ≠ 0 ∧ nAdj G b s ∧
         ∀ v < n, tval T n full v ≠ 0 → nAdj G v s →
           costP (graphInput G w) T n full b + wv (graphInput G w) n b s ≤
             costP (graphInput G w) T n full v + wv (graphInput G w) n v s)) ∧
      τ'.clk ≤ τ.clk + outC n := by
  have hM : (ctxOf G w).M = Mb n := rfl
  have hsqM := sq_le_Mb n
  rcases hsel with ⟨a1, a2⟩ | ⟨a1, a2, a3, a4, a5, a6⟩
  · have cf : ¬ (Cond.nle 603 705).eval τ := by simp [Cond.eval, h603, a1]
    refine ⟨_, .iteF _ _ _ _ _ (by simp [Cond.wf]) cf (.emit _ 600 (by norm_num)), [0], ?_,
      Or.inl ⟨rfl, a2⟩, ?_⟩
    · simp [h600]
    · simp [outC]
  · have ct : (Cond.nle 603 705).eval τ := by simp [Cond.eval, h603, a1]
    set b := τ.nat 706
    set slot := full * n + b
    have hsb : slot * n + n ≤ Mb n := slot_bound hfull a2
    have hslM : slot ≤ Mb n := by
      have : slot ≤ slot * n := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hval : tval T n full b ≠ 0 := a3
    have hL := snd_tlen hsnd a2 hval
    set σ1 : HState := { τ.tick.tick with out := τ.tick.nat 603 :: τ.tick.out }
    have e1 : Exec (ctxOf G w) (.emit 603) τ.tick σ1 := .emit _ 603 (by norm_num)
    have n1 : ∀ a, σ1.nat a = τ.nat a := fun a => rfl
    obtain ⟨σ2, e2, h2, m2⟩ := mulS_exec (ctx := ctxOf G w) 701 605 0 704 σ1 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [n1, n1, h605, hn, hM]; exact le_trans (Nat.le_add_right _ _) hslM)
      (by rw [n1, hn, hM]; omega)
    rw [n1, n1, h605, hn] at h2
    have f2 : ∀ a, a ≠ 701 → a ≠ 704 → σ2.nat a = τ.nat a := fun a h1 h2 => by rw [m2.1 a (by omega)]; rfl
    set σ3 := (σ2.setN 701 (σ2.nat 701 + σ2.nat 706)).tick
    have e3 : Exec (ctxOf G w) (.nadd 701 701 706) σ2 σ3 :=
      .nadd _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
        (by rw [h2, f2 706 (by norm_num) (by norm_num), hM]; exact hslM)
    have s3 : σ3.nat 701 = slot := by
      simp only [σ3, tick_nat, setN_nat, if_pos rfl]
      rw [h2, f2 706 (by norm_num) (by norm_num)]; simp [slot, b]
    have f3 : ∀ a, a ≠ 701 → a ≠ 704 → σ3.nat a = τ.nat a := fun a h1 h2 => by
      simp only [σ3, tick_nat, setN_nat, if_neg h1]; exact f2 a h1 h2
    obtain ⟨σ4, e4, h4, m4⟩ := mulS_exec (ctx := ctxOf G w) 708 701 0 704 σ3 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [s3, f3 0 (by norm_num) (by norm_num), hn, hM]; omega)
      (by rw [f3 0 (by norm_num) (by norm_num), hn, hM]; omega)
    rw [s3, f3 0 (by norm_num) (by norm_num), hn] at h4
    set σ5 := (σ4.setN 709 (σ4.arr 33 (σ4.nat 701))).tick
    have e5 : Exec (ctxOf G w) (.nget 709 33 701) σ4 σ5 :=
      .nget _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
    have arr4 : ∀ A i, A < 64 → σ4.arr A i = τ.arr A i := fun A i hA => by
      rw [m4.arr (fun a ha => by omega)]
      simp only [σ3, arr_def, tick_nat, setN_nat, if_neg (arrAddr_ne_var (show 701 < 1024 by norm_num))]
      rw [← arr_def, m2.arr (fun a ha => by omega)]; rfl
    have s5_709 : σ5.nat 709 = tlen T n full b := by
      simp only [σ5, tick_nat, setN_nat, if_pos rfl]
      rw [m4.1 701 (by omega), s3, arr4 33 _ (by norm_num), hT 33 _ (by simp)]; rfl
    have s5_708 : σ5.nat 708 = slot * n := by simp [σ5, h4]
    have arr5 : ∀ A i, A < 64 → σ5.arr A i = τ.arr A i := fun A i hA => by
      rw [setN_tick_arr (by norm_num)]; exact arr4 A i hA
    obtain ⟨σ6, e6, o6, c6⟩ := emitL_exec (ctx := ctxOf G w) σ5
      (by rw [s5_708, s5_709, hM]; omega)
    have hpath : (List.range (σ5.nat 709)).map (fun p => σ5.arr 31 (σ5.nat 708 + p)) =
        tpath T n full b := by
      unfold tpath; rw [s5_709]
      exact List.map_congr_left (fun p _ => by rw [s5_708, arr5 31 _ (by norm_num), hT 31 _ (by simp)])
    have o5 : σ5.out = 1 :: τ.out := by
      have : σ4.out = σ3.out := m4.2.2.1
      have : σ2.out = σ1.out := m2.2.2.1
      simp only [σ5, σ3, tick_out, setN_out]
      rw [m4.2.2.1]; simp only [σ3, tick_out, setN_out]; rw [m2.2.2.1]
      show τ.nat 603 :: τ.out = 1 :: τ.out
      rw [h603]
    refine ⟨σ6, .iteT _ _ _ _ _ (by simp [Cond.wf]) ct (.seq _ _ _ _ _ e1 (.seq _ _ _ _ _ e2
      (.seq _ _ _ _ _ e3 (.seq _ _ _ _ _ e4 (.seq _ _ _ _ _ e5 e6))))), 1 :: tpath T n full b, ?_,
      Or.inr ⟨b, a2, rfl, a3, a4, fun v hv h1 h2 => by rw [← a5]; exact a6 v hv h1 h2⟩, ?_⟩
    · rw [o6, hpath, o5]; simp
    · have k2 := m2.2.2.2; have k4 := m4.2.2.2
      rw [n1, hn] at k2; rw [f3 0 (by norm_num) (by norm_num), hn] at k4
      rw [s5_709] at c6
      have : σ1.clk = τ.clk + 2 := rfl
      have : σ3.clk = σ2.clk + 1 := rfl
      have : σ5.clk = σ4.clk + 1 := rfl
      unfold outC; omega
end PTSP.P5

end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace PTSP.P5
open PTSP ProportionalTSP.Exact HState
open scoped Classical
def initA : Stmt :=
  .seq (.nconst 600 0) (.seq (.nconst 603 1) (.seq (.nget 601 2 600) (.seq (pow2S 602 601 604)
    (.seq (pow2S 605 0 604) (.seq (.nsubi 605 605 1) (.seq (mulS 606 602 0 604)
      (.nadd 606 606 601)))))))
def initB : Stmt :=
  .seq (.nset 30 606 603) (.seq (.nset 33 606 603) (.seq (mulS 607 606 0 604) (.nset 31 607 601)))
def initS : Stmt := .seq initA initB
def initC (n : ℕ) : ℕ := 15 * n + 30
theorem initA_wrN : ∀ a ∈ wrN initA, 600 ≤ a ∧ a ≤ 606 := by
  intro a ha
  simp only [initA, pow2S, mulS, forLoop, wrN, List.mem_append, List.mem_cons, List.mem_nil_iff,
    or_false] at ha
  omega
set_option maxHeartbeats 2000000 in
theorem initS_spec {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (s : ℕ) (mk : ℕ → ℕ)
    (σ : HState) (hn : σ.nat 0 = n) (hs : s < n) (h2 : σ.arr 2 0 = s)
    (h30 : ∀ i, σ.arr 30 i = 0) (h16 : ∀ i, σ.arr 16 i = mk i) :
    ∃ σ', Exec (ctxOf G w) initS σ σ' ∧ ConstOK n mk σ' ∧ σ'.nat 601 = s ∧
      σ'.nat 602 = 2 ^ s ∧ σ'.nat 605 = 2 ^ n - 1 ∧
      (∀ a, a < 600 → σ'.nat a = σ.nat a) ∧
      (∀ A i, A < 64 → A ≠ 30 → A ≠ 31 → A ≠ 33 → σ'.arr A i = σ.arr A i) ∧
      σ'.out = σ.out ∧ Snd G s σ' ∧ CovNow G (graphInput G w) s mk 0 σ' ∧
      σ'.clk ≤ σ.clk + initC n := by
  have hM : (ctxOf G w).M = Mb n := rfl
  have hsqM := sq_le_Mb n
  have h2M := two_pow_le_Mb n
  have hs2 : 2 ^ s + 1 ≤ 2 ^ n := by
    have := Nat.pow_lt_pow_right (show 1 < 2 by norm_num) hs; omega
  have hsb : (2 ^ s * n + s) * n + n ≤ Mb n := slot_bound hs2 hs
  have hslM : 2 ^ s * n + s ≤ Mb n := by
    have : 2 ^ s * n + s ≤ (2 ^ s * n + s) * n := Nat.le_mul_of_pos_right _ (by omega)
    omega
  set σ1 := (σ.setN 600 0).tick
  set σ2 := (σ1.setN 603 1).tick
  set σ3 := (σ2.setN 601 (σ2.arr 2 (σ2.nat 600))).tick
  have e1 : Exec (ctxOf G w) (.nconst 600 0) σ σ1 := .nconst _ _ _ (by norm_num) (Nat.zero_le _)
  have e2 : Exec (ctxOf G w) (.nconst 603 1) σ1 σ2 := .nconst _ _ _ (by norm_num) (by rw [hM]; omega)
  have e3 : Exec (ctxOf G w) (.nget 601 2 600) σ2 σ3 :=
    .nget _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have s3 : ∀ a, σ3.nat a = if a = 601 then s else if a = 603 then 1 else if a = 600 then 0
      else σ.nat a := by
    intro a
    have q : σ2.nat 600 = 0 := by simp [σ2, σ1]
    have r : σ2.arr 2 0 = s := by
      simp only [σ2, σ1, arr_def, tick_nat, setN_nat, arrAddr_eq_small (show 603 < 1024 by norm_num),
        arrAddr_eq_small (show 600 < 1024 by norm_num), if_false]; exact h2
    simp only [σ3, tick_nat, setN_nat, q, r]
    simp only [σ2, σ1, tick_nat, setN_nat]
  have s3_0 : σ3.nat 0 = n := by rw [s3]; simp [hn]
  have s3_601 : σ3.nat 601 = s := by rw [s3]; simp
  obtain ⟨σ4, e4, b4, m4⟩ := pow2S_exec (ctx := ctxOf G w) 602 601 604 σ3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [s3_601, hM]; omega)
  rw [s3_601] at b4
  obtain ⟨σ5, e5, b5, m5⟩ := pow2S_exec (ctx := ctxOf G w) 605 0 604 σ4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [m4.1 0 (by omega), s3_0, hM]; omega)
  rw [m4.1 0 (by omega), s3_0] at b5
  set σ6 := (σ5.setN 605 (σ5.nat 605 - 1)).tick
  have e6 : Exec (ctxOf G w) (.nsubi 605 605 1) σ5 σ6 :=
    .nsubi _ _ _ _ (by norm_num) (by norm_num) (by rw [hM]; omega)
  have n6 : ∀ a, a ≠ 602 → a ≠ 604 → a ≠ 605 → σ6.nat a = σ3.nat a := fun a h1 h2 h3 => by
    simp only [σ6, tick_nat, setN_nat, if_neg h3]; rw [m5.1 a (by omega), m4.1 a (by omega)]
  have s6_602 : σ6.nat 602 = 2 ^ s := by
    simp only [σ6, tick_nat, setN_nat, if_neg (show (602:ℕ) ≠ 605 by norm_num)]
    rw [m5.1 602 (by omega), b4]
  have s6_605 : σ6.nat 605 = 2 ^ n - 1 := by simp [σ6, b5]
  obtain ⟨σ7, e7, b7, m7⟩ := mulS_exec (ctx := ctxOf G w) 606 602 0 604 σ6 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [s6_602, n6 0 (by omega) (by omega) (by omega), s3_0, hM]; omega)
    (by rw [n6 0 (by omega) (by omega) (by omega), s3_0, hM]; omega)
  rw [s6_602, n6 0 (by omega) (by omega) (by omega), s3_0] at b7
  set σ8 := (σ7.setN 606 (σ7.nat 606 + σ7.nat 601)).tick
  have n7 : ∀ a, a ≠ 606 → a ≠ 604 → σ7.nat a = σ6.nat a := fun a h1 h2 => m7.1 a (by omega)
  have s7_601 : σ7.nat 601 = s := by
    rw [n7 601 (by omega) (by omega), n6 601 (by omega) (by omega) (by omega), s3_601]
  have e8 : Exec (ctxOf G w) (.nadd 606 606 601) σ7 σ8 :=
    .nadd _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by rw [b7, s7_601, hM]; omega)
  set slot0 := 2 ^ s * n + s
  have s8_606 : σ8.nat 606 = slot0 := by
    simp only [σ8, tick_nat, setN_nat, if_pos rfl]; rw [b7, s7_601]; simp [slot0]
  set σ9 := (σ8.setN (arrAddr 30 (σ8.nat 606)) (σ8.nat 603)).tick
  have e9 : Exec (ctxOf G w) (.nset 30 606 603) σ8 σ9 :=
    .nset _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
  set σ10 := (σ9.setN (arrAddr 33 (σ9.nat 606)) (σ9.nat 603)).tick
  have e10 : Exec (ctxOf G w) (.nset 33 606 603) σ9 σ10 :=
    .nset _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have s8_603 : σ8.nat 603 = 1 := by
    simp only [σ8, tick_nat, setN_nat, if_neg (show (603:ℕ) ≠ 606 by norm_num)]
    rw [n7 603 (by omega) (by omega), n6 603 (by omega) (by omega) (by omega), s3]; simp
  have small10 : ∀ a, a < 1024 → σ10.nat a = σ8.nat a := fun a ha => by
    simp only [σ10, σ9, tick_nat, setN_nat, small_eq_arrAddr ha, if_false]
  have s9_606 : σ9.nat 606 = slot0 := by
    simp only [σ9, tick_nat, setN_nat, small_eq_arrAddr (show 606 < 1024 by norm_num), if_false]
    exact s8_606
  have s9_603 : σ9.nat 603 = 1 := by
    simp only [σ9, tick_nat, setN_nat, small_eq_arrAddr (show 603 < 1024 by norm_num), if_false]
    exact s8_603
  have s8 : ∀ a, a < 600 → σ8.nat a = σ.nat a := fun a ha => by
    simp only [σ8, tick_nat, setN_nat, if_neg (show a ≠ 606 by omega)]
    rw [n7 a (by omega) (by omega), n6 a (by omega) (by omega) (by omega), s3]
    simp [show a ≠ 601 by omega, show a ≠ 603 by omega, show a ≠ 600 by omega]
  have s10_606 : σ10.nat 606 = slot0 := by rw [small10 606 (by norm_num), s8_606]
  have s10_0 : σ10.nat 0 = n := by rw [small10 0 (by norm_num), s8 0 (by omega), hn]
  obtain ⟨σ11, e11, b11, m11⟩ := mulS_exec (ctx := ctxOf G w) 607 606 0 604 σ10 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [s10_606, s10_0, hM]; omega) (by rw [s10_0, hM]; omega)
  set σ12 := (σ11.setN (arrAddr 31 (σ11.nat 607)) (σ11.nat 601)).tick
  have e12 : Exec (ctxOf G w) (.nset 31 607 601) σ11 σ12 :=
    .nset _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have small12 : ∀ a, a < 1024 → a ≠ 607 → a ≠ 604 → σ12.nat a = σ8.nat a := fun a ha h1 h2 => by
    simp only [σ12, tick_nat, setN_nat, small_eq_arrAddr ha, if_false]
    rw [m11.1 a (by omega), small10 a ha]
  have b11' : σ11.nat 607 = slot0 * n := by rw [b11, s10_606, s10_0]
  have s11_601 : σ11.nat 601 = s := by
    rw [m11.1 601 (by omega), small10 601 (by norm_num)]
    simp only [σ8, tick_nat, setN_nat, if_neg (show (601:ℕ) ≠ 606 by norm_num)]
    exact s7_601
  have q12 : ∀ x, σ12.nat x = if x = arrAddr 31 (slot0 * n) then s else σ11.nat x := by
    intro x; simp only [σ12, tick_nat, setN_nat, b11', s11_601]
  have q10 : ∀ x, σ10.nat x = if x = arrAddr 33 slot0 then 1 else σ9.nat x := by
    intro x; simp only [σ10, tick_nat, setN_nat, s9_606, s9_603]
  have q9 : ∀ x, σ9.nat x = if x = arrAddr 30 slot0 then 1 else σ8.nat x := by
    intro x; simp only [σ9, tick_nat, setN_nat, s8_606, s8_603]
  have arr12 : ∀ A i, A < 64 → σ12.arr A i =
      if A = 31 ∧ i = slot0 * n then s else if A = 33 ∧ i = slot0 then 1 else
      if A = 30 ∧ i = slot0 then 1 else σ.arr A i := by
    intro A i hA
    have q8 : σ8.arr A i = σ.arr A i := by
      simp only [σ8, setN_tick_arr (show 606 < 1024 by norm_num)]
      rw [m7.arr (fun a ha => by omega)]
      simp only [σ6, setN_tick_arr (show 605 < 1024 by norm_num)]
      rw [m5.arr (fun a ha => by omega), m4.arr (fun a ha => by omega)]
      simp only [σ3, σ2, σ1, setN_tick_arr (show 601 < 1024 by norm_num),
        setN_tick_arr (show 603 < 1024 by norm_num), setN_tick_arr (show 600 < 1024 by norm_num)]
    have h11 : σ11.arr A i = σ10.arr A i := m11.arr (fun a ha => by omega) A i
    simp only [arr_def] at q8 h11 ⊢
    rw [q12, h11, q10, q9, q8]
    simp only [arrAddr_eq_arrAddr hA (show 31 < 64 by norm_num),
      arrAddr_eq_arrAddr hA (show 33 < 64 by norm_num), arrAddr_eq_arrAddr hA (show 30 < 64 by norm_num)]
  have hval : ∀ c v, tval σ12 n c v = if c * n + v = slot0 then 1 else 0 := by
    intro c v; unfold tval
    rw [arr12 30 _ (by norm_num)]
    simp only [show ¬ ((30:ℕ) = 31) by norm_num, show ¬ ((30:ℕ) = 33) by norm_num, false_and,
      if_false, true_and]
    split_ifs
    · rfl
    · exact h30 _
  have t1 : σ12.arr 33 slot0 = 1 := by rw [arr12 33 _ (by norm_num)]; simp
  have t2 : σ12.arr 31 (slot0 * n) = s := by rw [arr12 31 _ (by norm_num)]; simp
  have hpath0 : tpath σ12 n (2 ^ s) s = [s] := by
    have : tpath σ12 n (2 ^ s) s =
        (List.range (σ12.arr 33 slot0)).map (fun p => σ12.arr 31 (slot0 * n + p)) := rfl
    rw [this, t1, List.range_one, List.map_cons, List.map_nil, Nat.add_zero, t2]
  have hsnd : Snd G s σ12 := by
    intro c v hv ht
    rw [hval] at ht
    split_ifs at ht with hc
    · obtain ⟨rfl, rfl⟩ := slot_inj hv hs hc
      rw [hpath0]; exact GoodP_single G hs
    · exact absurd rfl ht
  refine ⟨σ12, .seq _ _ _ _ _ (.seq _ _ _ _ _ e1 (.seq _ _ _ _ _ e2 (.seq _ _ _ _ _ e3
    (.seq _ _ _ _ _ e4 (.seq _ _ _ _ _ e5 (.seq _ _ _ _ _ e6 (.seq _ _ _ _ _ e7 e8)))))))
    (.seq _ _ _ _ _ e9 (.seq _ _ _ _ _ e10 (.seq _ _ _ _ _ e11 e12))), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hsnd, ?_, ?_⟩
  · refine ⟨by rw [small12 0 (by norm_num) (by norm_num) (by norm_num), s8 0 (by omega), hn],
      by rw [small12 600 (by norm_num) (by norm_num) (by norm_num)]
         simp only [σ8, tick_nat, setN_nat, if_neg (show (600:ℕ) ≠ 606 by norm_num)]
         rw [n7 600 (by omega) (by omega), n6 600 (by omega) (by omega) (by omega), s3]; simp,
      by rw [small12 603 (by norm_num) (by norm_num) (by norm_num), s8_603], fun i => ?_⟩
    rw [arr12 16 i (by norm_num)]; simp; exact h16 i
  · rw [small12 601 (by norm_num) (by norm_num) (by norm_num)]
    simp only [σ8, tick_nat, setN_nat, if_neg (show (601:ℕ) ≠ 606 by norm_num)]; exact s7_601
  · rw [small12 602 (by norm_num) (by norm_num) (by norm_num)]
    simp only [σ8, tick_nat, setN_nat, if_neg (show (602:ℕ) ≠ 606 by norm_num)]
    rw [n7 602 (by omega) (by omega), s6_602]
  · rw [small12 605 (by norm_num) (by norm_num) (by norm_num)]
    simp only [σ8, tick_nat, setN_nat, if_neg (show (605:ℕ) ≠ 606 by norm_num)]
    rw [n7 605 (by omega) (by omega), s6_605]
  · intro a ha; rw [small12 a (by omega) (by omega) (by omega), s8 a ha]
  · intro A i hA h1 h2 h3; rw [arr12 A i hA]; simp [h1, h2, h3]
  · simp only [σ12, σ10, σ9, σ8, σ6, σ3, σ2, σ1, tick_out, setN_out]
    rw [m11.2.2.1]; simp only [σ10, σ9, σ8, tick_out, setN_out]
    rw [m7.2.2.1]; simp only [σ6, tick_out, setN_out]
    rw [m5.2.2.1, m4.2.2.1]; rfl
  · intro P hP v hv
    rw [PA.zero hP] at hv ⊢
    simp only [List.getLast?_singleton, Option.some.injEq] at hv
    subst hv
    refine ⟨by rw [hval]; simp [codeL_single, slot0], ?_⟩
    unfold costP; rw [codeL_single, hpath0]
  · have k4 := m4.2.2.2; have k5 := m5.2.2.2; have k7 := m7.2.2.2; have k11 := m11.2.2.2
    rw [s3_601] at k4
    rw [m4.1 0 (by omega), s3_0] at k5
    rw [n6 0 (by omega) (by omega) (by omega), s3_0] at k7
    rw [s10_0] at k11
    have : σ3.clk = σ.clk + 3 := rfl
    have : σ6.clk = σ5.clk + 1 := rfl
    have : σ8.clk = σ7.clk + 1 := rfl
    have : σ10.clk = σ8.clk + 2 := rfl
    have : σ12.clk = σ11.clk + 1 := rfl
    unfold initC; omega
end PTSP.P5

end
section
set_option linter.unusedVariables false
namespace PTSP.P5
open PTSP ProportionalTSP.Exact
theorem mul_le_mul3 {a b c d : ℕ} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d := Nat.mul_le_mul h1 h2
theorem bnd_step {n N X Y : ℕ} (hN : n + 1 = N) (hX : X ≤ Y) (hY : 1 ≤ Y) :
    2 + n * (X + 2) ≤ 4 * (N * Y) := by
  have : n * (X + 2) ≤ n * (Y + 2 * Y) := Nat.mul_le_mul_left _ (by omega)
  have h3 : n * (Y + 2 * Y) = 3 * (n * Y) := by ring
  have h4 : N * Y = n * Y + Y := by rw [← hN]; ring
  omega
theorem extBodyC_le (n : ℕ) : extBodyC n ≤ 128 * (n + 1) ^ 2 := by
  unfold extBodyC; rw [relaxCost_eq]; nlinarith
theorem extCost_le (n : ℕ) : ∀ k, extCost k n ≤ 2 ^ (8 + 3 * k) * (n + 1) ^ (k + 2)
  | 0 => by simp [extCost]
  | k + 1 => by
    have ih := extCost_le n k
    have hb := extBodyC_le n
    set N := n + 1 with hN
    have hN1 : 1 ≤ N := by omega
    have p1 : N ^ 2 ≤ N ^ (k + 2) := Nat.pow_le_pow_right hN1 (by omega)
    have p2 : 1 ≤ N ^ (k + 2) := Nat.one_le_pow _ _ hN1
    have p3 : 128 ≤ 2 ^ (8 + 3 * k) := le_trans (by norm_num : 128 ≤ 2 ^ 8)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
    have q : 128 * N ^ 2 ≤ 2 ^ (8 + 3 * k) * N ^ (k + 2) := Nat.mul_le_mul p3 p1
    have hX : extBodyC n + extCost k n ≤ 2 ^ (8 + 3 * k) * N ^ (k + 2) * 2 := by omega
    have hY : 1 ≤ 2 ^ (8 + 3 * k) * N ^ (k + 2) * 2 := by
      have : 1 ≤ 2 ^ (8 + 3 * k) := Nat.one_le_two_pow
      have := Nat.mul_le_mul this p2; omega
    have := bnd_step (n := n) (N := N) hN.symm hX hY
    simp only [extCost]
    calc 2 + n * (extBodyC n + extCost k n + 2) ≤ 4 * (N * (2 ^ (8 + 3 * k) * N ^ (k + 2) * 2)) := this
      _ = 2 ^ (8 + 3 * (k + 1)) * N ^ (k + 1 + 2) := by ring
theorem procCost_le (n : ℕ) : procCost n + 3 ≤ 2 ^ 21 * (n + 1) ^ 6 := by
  have h3 := extCost_le n 3
  set N := n + 1 with hN
  have hN1 : 1 ≤ N := by omega
  have p5 : 1 ≤ N ^ 5 := Nat.one_le_pow _ _ hN1
  have hn5 : n ≤ N ^ 5 := le_trans (by omega) (Nat.le_self_pow (by norm_num) N)
  have hX : procBodyC n ≤ 2 ^ 18 * N ^ 5 := by
    unfold procBodyC; norm_num at h3 ⊢; omega
  have := bnd_step (n := n) (N := N) hN.symm hX (by omega)
  unfold procCost
  have e : 4 * (N * (2 ^ 18 * N ^ 5)) = 2 ^ 20 * N ^ 6 := by ring
  have p6 : 1 ≤ N ^ 6 := Nat.one_le_pow _ _ hN1
  rw [e] at this; omega
theorem dpC_le (n K : ℕ) : dpC n K ≤ 2 ^ 23 * (n + 1) ^ 7 * (K + 1) := by
  have hp := procCost_le n
  set N := n + 1 with hN
  have hN1 : 1 ≤ N := by omega
  have hX : roundCost n K ≤ 2 ^ 21 * N ^ 6 * (K + 1) := by
    unfold roundCost; rw [mul_comm (K + 1)]; exact Nat.mul_le_mul_right _ hp
  have hY : 1 ≤ 2 ^ 21 * N ^ 6 * (K + 1) := by
    have := Nat.one_le_pow 6 N hN1; nlinarith
  have := bnd_step (n := n) (N := N) hN.symm hX hY
  unfold dpC
  calc 2 + n * (roundCost n K + 2) ≤ 4 * (N * (2 ^ 21 * N ^ 6 * (K + 1))) := this
    _ = 2 ^ 23 * N ^ 7 * (K + 1) := by ring
theorem rest_le (n : ℕ) : initC n + selC n + outC n ≤ 2 ^ 12 * (n + 1) ^ 3 := by
  unfold initC selC outC finBodyC candC
  set N := n + 1 with hN
  have hn : n ≤ N := by omega
  have h1 : n * (6 * n + 13 + (3 * (n * n) + 18 * n + 20) + 2) ≤ N * (6 * N + 13 + (3 * (N * N) + 18 * N + 20) + 2) :=
    Nat.mul_le_mul hn (by nlinarith)
  have hN1 : 1 ≤ N := by omega
  have e : N * (6 * N + 13 + (3 * (N * N) + 18 * N + 20) + 2) = 3 * N ^ 3 + 24 * N ^ 2 + 35 * N := by ring
  have q1 : N ≤ N ^ 3 := Nat.le_self_pow (by norm_num) N
  have q2 : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right hN1 (by norm_num)
  have q0 : 1 ≤ N ^ 3 := Nat.one_le_pow _ _ hN1
  omega
theorem total_le (n K : ℕ) :
    initC n + dpC n K + selC n + outC n ≤ pf n * (K + 1) := by
  have h1 := dpC_le n K
  have h2 := rest_le n
  unfold pf
  set N := n + 1
  have hN1 : 1 ≤ N := by omega
  have q1 : N ^ 7 ≤ N ^ 12 := Nat.pow_le_pow_right hN1 (by norm_num)
  have q2 : N ^ 3 ≤ N ^ 12 := Nat.pow_le_pow_right hN1 (by norm_num)
  have a1 : 2 ^ 23 * N ^ 7 * (K + 1) ≤ 2 ^ 23 * N ^ 12 * (K + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ q1)
  have a2 : 2 ^ 12 * N ^ 3 ≤ 2 ^ 12 * N ^ 12 * (K + 1) :=
    le_trans (Nat.mul_le_mul_left _ q2) (Nat.le_mul_of_pos_right _ (by omega))
  have a3 : 2 ^ 23 * N ^ 12 * (K + 1) + 2 ^ 12 * N ^ 12 * (K + 1) ≤ 2 ^ 30 * N ^ 12 * (K + 1) := by
    have : 2 ^ 23 * N ^ 12 * (K + 1) + 2 ^ 12 * N ^ 12 * (K + 1) = (2 ^ 23 + 2 ^ 12) * (N ^ 12 * (K + 1)) := by ring
    rw [this, show 2 ^ 30 * N ^ 12 * (K + 1) = 2 ^ 30 * (N ^ 12 * (K + 1)) by ring]
    exact Nat.mul_le_mul_right _ (by norm_num)
  omega
end PTSP.P5

end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace PTSP.P5
open PTSP ProportionalTSP.Exact HState
open scoped Classical
theorem adm_facts {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
    {F : Finset (Finset (Fin n))} {s : Fin n} {mk : ℕ → ℕ} (hF : ∀ U ∈ F, mk (code U) = 1)
    {ys : List (Fin n)} (h : Admissible G F s ys) :
    ∃ v, v < n ∧ PA G s.val mk n (ys.map Fin.val) ∧ (ys.map Fin.val).getLast? = some v ∧
      codeL (ys.map Fin.val) = 2 ^ n - 1 ∧ nAdj G v s.val ∧
      tourCost w (cycleEdges ys) = costL (graphInput G w) n (ys.map Fin.val) +
        wv (graphInput G w) n v s.val := by
  have hPA := adm_PA hF h
  obtain ⟨ht, hhead, -⟩ := h
  have h3 := ht.1
  have hlen : 0 < ys.length := by omega
  have h0 : ys[0]'hlen = s := by
    cases ys with
    | nil => simp at hlen
    | cons a l => simpa using hhead
  refine ⟨(ys[ys.length - 1]'(by omega)).val, (ys[ys.length - 1]'(by omega)).2, hPA, ?_, ?_, ?_, ?_⟩
  · rw [List.getLast?_map, List.getLast?_eq_getElem?]
    simp [List.getElem?_eq_getElem (show ys.length - 1 < ys.length by omega)]
  · have hc := codeL_range n
    have : codeL (ys.map Fin.val) = codeL (List.range n) := by
      apply codeL_congr
      ext x
      simp only [List.mem_toFinset, List.mem_map, List.mem_range]
      constructor
      · rintro ⟨y, -, rfl⟩; exact y.2
      · intro hx
        refine ⟨⟨x, hx⟩, ?_, rfl⟩
        have : (⟨x, hx⟩ : Fin n) ∈ ys.toFinset := by rw [ht.2.2.1]; exact Finset.mem_univ _
        simpa using this
    omega
  · have := (tour_adj ht).2
    rw [h0] at this
    exact nAdj_of_adj this
  · rw [adm_cost G w ht, h0]
end PTSP.P5
namespace PTSP
open ProportionalTSP.Exact HState P5
open scoped Classical
def phase5 : Stmt := .seq initS (.seq dpS (.seq selS outS))
theorem phase5_pf : Phase5Spec phase5 := by
  intro n m k _ _ G w ρ hkm h3 σ₀ henc h4 hz σ hσ
  subst hσ
  set s : Fin n := ρ (.inr 0) with hsdef
  set I := graphInput G w
  set F := famN G w ρ
  set K := F.card
  set mk : ℕ → ℕ := fun i => σ.arr 16 i
  obtain ⟨hn, -, -, -, h2r, -, -⟩ := henc
  have h2 : σ.arr 2 0 = s.val := by simpa using h2r 0
  have hs : s.val < n := s.2
  have h4' := h4
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h4'
  have hF : ∀ U ∈ F, mk (code U) = 1 := fun U hU => (b2 U).2 hU
  obtain ⟨σ1, e1, c1, s601, s602, s605, n1, a1, o1, snd1, cov1, cl1⟩ :=
    initS_spec G w s.val mk σ hn hs h2 (fun i => hz 30 (by norm_num) le_rfl i) (fun i => rfl)
  have hK : K ≤ 2 ^ n := famN_card_le G w ρ
  have a17 : ∀ i, σ1.arr 17 i = σ.arr 17 i := fun i =>
    a1 17 i (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h17 : ∀ i < K, σ1.arr 17 i + 1 ≤ 2 ^ n := by
    intro i hi
    obtain ⟨U, -, hU⟩ := b6 i hi
    rw [a17, hU]
    have e : code U = codeL (U.toList.map Fin.val) := by
      rw [← code_eq_codeL, Finset.toList_toFinset]
    rw [e]
    exact codeL_le (fun x hx => by
      simp only [List.mem_map] at hx; obtain ⟨y, -, rfl⟩ := hx; exact y.2)
  have hcov17 : ∀ c, mk c = 1 → ∃ i < K, σ1.arr 17 i = c := by
    intro c hc
    obtain ⟨i, hi, hic⟩ := cover h4 hc
    exact ⟨i, hi, by rw [a17]; exact hic⟩
  have h450 : σ1.nat 450 = K := by rw [n1 450 (by norm_num)]; exact b4
  obtain ⟨σ2, e2, snd2, cov2, n2, a2, o2, cl2⟩ :=
    dp_spec G w s.val mk K hs σ1 c1 s602 h450 hK h17 hcov17 snd1 cov1
  obtain ⟨c10, c1600, c1603, c116⟩ := c1
  have hfull : 2 ^ n - 1 + 1 ≤ 2 ^ n := by have := Nat.one_le_two_pow (n := n); omega
  obtain ⟨σ3, e3, sel3, n3, a3, o3, cl3⟩ := selS_spec G w s.val (2 ^ n - 1) σ2
    (by rw [n2 0 (by norm_num), c10]) (by rw [n2 600 (by norm_num), c1600])
    (by rw [n2 603 (by norm_num), c1603]) hs (by rw [n2 601 (by norm_num), s601]) hfull
    (by rw [n2 605 (by norm_num), s605]) snd2
  have hT : TabSame σ2 σ3 := fun A i hA => a3 A i (by omega)
  obtain ⟨σ4, e4, ans, hout, hans, cl4⟩ := outS_spec G w s.val (2 ^ n - 1) σ2 σ3
    (by rw [n3 0 (by norm_num), n2 0 (by norm_num), c10])
    (by rw [n3 600 (by norm_num), n2 600 (by norm_num), c1600])
    (by rw [n3 603 (by norm_num), n2 603 (by norm_num), c1603]) hfull
    (by rw [n3 605 (by norm_num), n2 605 (by norm_num), s605]) snd2 hT sel3
  refine ⟨σ4, .seq _ _ _ _ _ e1 (.seq _ _ _ _ _ e2 (.seq _ _ _ _ _ e3 e4)), ans, ?_, ?_, ?_⟩
  · rw [hout, o3, o2, o1]
  · rcases hans with ⟨rfl, hnone⟩ | ⟨b, hb, rfl, hbv, hba, hopt⟩
    · left
      refine ⟨rfl, fun xs hxs => ?_⟩
      obtain ⟨v, hv, hPA, hlast, hcode, hadj, -⟩ := adm_facts G w hF hxs
      have := (cov2 _ hPA v hlast).1
      rw [hcode] at this
      exact hnone v hv ⟨this, hadj⟩
    · right
      set P := tpath σ2 n (2 ^ n - 1) b
      have hg : GoodP G s.val (2 ^ n - 1) b P := snd2 _ b hb hbv
      obtain ⟨xs, hxs⟩ := exists_fin_list P hg.2.2.2.1
      obtain ⟨htour, hcost⟩ := final_tour G w hg hba h3 hxs
      refine ⟨xs, by rw [hxs], htour, fun ys hys => ?_⟩
      obtain ⟨v, hv, hPA, hlast, hcode, hadj, hcy⟩ := adm_facts G w hF hys
      obtain ⟨t1, t2⟩ := cov2 _ hPA v hlast
      rw [hcode] at t1 t2
      have := hopt v hv t1 hadj
      have hP : costP I σ2 n (2 ^ n - 1) b = costL I n P := rfl
      rw [hcost, hcy]
      linarith
  · have := total_le n K
    omega
set_option maxRecDepth 100000 in
theorem phase5_writes : (∀ a ∈ wrN phase5, 600 ≤ a ∧ a ≤ 799) ∧
    (∀ A ∈ wrA phase5, 30 ≤ A ∧ A ≤ 33) ∧ (∀ a ∈ wrR phase5, 600 ≤ a ∧ a ≤ 799) := by
  simp only [phase5, initS, initA, initB, dpS, roundBody, procU, procBody, copyP, extS, extBody,
    relax, wr, copyQ, costArr, wS, adjS, tbS, pow2S, mulS, forLoop, selS, finLoop, finBody, cand, upd,
    outS, outT, emitL, wrN, wrA, wrR, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false,
    List.nil_append, List.append_nil]
  refine ⟨?_, ?_, ?_⟩ <;> intro a ha <;> omega
end PTSP

end


