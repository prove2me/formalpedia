-- Prove2me | Definitions.hex_4f.hex_f5.Def_TFIMPhaseDiagram_Classical_M11L_MB3a
-- name    : TFIMPhaseDiagram_Classical_M11L_MB3a
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T01:10:12.229329+00:00
-- url     : https://prove2.me/theorems/4ff57a1d-42db-5f66-81bc-8b66610b5b5d
-- title:
--   Theorem 11 program verification, module MB3a
-- statement:
--   Library module `MB3a` of the machine-checked verification of the real-RAM program behind Theorem 11 (computational phase diagram of the transverse-field Ising model): the Proposition 15 cycle sampler, the main program, Hoare-style step-exact specifications of its blocks and loops, the law of the block-Glauber chain it runs, and the probabilistic accuracy analysis. The module consists of definitions and fully proved supporting lemmas; it states no open problems.
-- source:
--   A computational phase diagram for the transverse field Ising model, Theorem 11 (proof, pp. 10-11), Propositions 8, 15, 16 and Theorem 12

import Definitions.hex_f8.hex_2c.Def_TFIMPhaseDiagram_Classical_M11L_MB2

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15P TFIMPhaseDiagram.Classical.MF
  TFIMPhaseDiagram.Classical.MI

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma spec_rsb {n : ℕ} {inpf : ℕ → ℝ} {len : ℕ} (ω : Tape) (t i j : ℕ) (hi : i < n) (hj : j < n) :
    Spec prog ω t 630 (RSInv n inpf len i j) 18 648 (RSInv n inpf len i (j + 1)) := by
  refine blk split_RSb0 str_RSb0 prelen_RSb0 len_RSb0 _ _ _ ?_
  rintro R N ⟨⟨k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40,
    k70, k71, copy, r10, r11, r49, r50, r51⟩, ⟨k66, k60, rowj, r34, r35, r36, r37, r38, r25, r26, r27, r52, r53, ae,
    flf, zf, fl0⟩, k61, r54⟩
  dsimp only at *
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  have hJ : R (JB n + i * n + j) = Jf n inpf i j := by
    have : i * n + j < n * n := by clear * - hi hj; nlinarith
    rw [show JB n + i * n + j = INB n + (3 + i * n + j) by omega, copy _ (by omega)]; rfl
  simp (disch := first | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | omega) only [b_RSb0, runList, stepI,
    Function.update_self, Function.update_of_ne, k2, k3, k66, k61, hJ, r54, ltz_eq, abs_eq']
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals dsimp only
  all_goals try (simp (disch := first | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | omega) only [Function.update_self, Function.update_of_ne, k2, k3, k79, k80, k81, k82,
    k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, k66, k60, k61, r10, r11, r49,
    r50, r51, r34, r35, r36, r37, r38, r25, r26, r27, r52, r53, rsv, Finset.sum_range_succ]; done)
  · intro a ha; simp (disch := first | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | omega) only [Function.update_of_ne]; exact copy a ha
  · intro k hk; simp (disch := first | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | omega) only [Function.update_of_ne]; exact rowj k hk
  · intro k hk; simp (disch := first | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | omega) only [Function.update_of_ne]; exact ae k hk
  · intro k hk; simp (disch := first | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | omega) only [Function.update_of_ne]; exact flf k hk
  · intro k hk; simp (disch := first | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | omega) only [Function.update_of_ne]; exact zf k hk
  · intro k hk; simp (disch := first | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | omega) only [Function.update_of_ne]; exact fl0 k hk

lemma spec_rs {n : ℕ} {inpf : ℕ → ℝ} {len : ℕ} (ω : Tape) (t i : ℕ) (hi : i < n) :
    Spec prog ω t 628 (RSInv n inpf len i 0) (2 + n * 20) 649 (RSInv n inpf len i n) := by
  have hinv : ∀ j ≤ n, ∀ x, RSInv n inpf len i j x → x.2 61 = j ∧ x.2 26 = n ∧ x.2 3 = 0 ∧ x.2 2 = 1 :=
    fun j _ x hx => ⟨hx.2.2.1, hx.1.n26, hx.1.n3, hx.1.n2⟩
  have hbody : ∀ j < n, Spec prog ω (tau t (fun _ => 19) j + 1) 630 (RSInv n inpf len i j) 19 628
      (RSInv n inpf len i (j + 1)) := by
    intro j hj
    have hJ : Spec prog ω (tau t (fun _ => 19) j + 1 + 18) 648 (RSInv n inpf len i (j + 1)) 1 628
        (RSInv n inpf len i (j + 1)) :=
      Spec.jmp _ 648 628 get_RSb1 _ (fun x hx => ⟨hx.1.n3, hx.1.n2⟩)
    exact Spec.seq' (spec_rsb ω _ i j hi hj) hJ (by norm_num)
  have := loop_gen (P := prog) (ω := ω) 628 649 61 26 630 get_RSh0 get_RSh1 n t (fun _ => 19) (RSInv n inpf len i)
    hinv hbody
  rwa [loopTime_const] at this

end TFIMPhaseDiagram.Classical.M11


