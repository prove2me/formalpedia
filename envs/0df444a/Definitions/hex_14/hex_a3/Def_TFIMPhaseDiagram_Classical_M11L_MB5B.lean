-- Prove2me | Definitions.hex_14.hex_a3.Def_TFIMPhaseDiagram_Classical_M11L_MB5B
-- name    : TFIMPhaseDiagram_Classical_M11L_MB5B
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:08:57.739372+00:00
-- url     : https://prove2.me/theorems/14a3da45-289e-503e-a772-3c8532274168
-- title:
--   Theorem 11 program verification, module MB5B
-- statement:
--   Library module `MB5B` of the machine-checked verification of the real-RAM program behind Theorem 11 (computational phase diagram of the transverse-field Ising model): the Proposition 15 cycle sampler, the main program, Hoare-style step-exact specifications of its blocks and loops, the law of the block-Glauber chain it runs, and the probabilistic accuracy analysis. The module consists of definitions and fully proved supporting lemmas; it states no open problems.
-- source:
--   A computational phase diagram for the transverse field Ising model, Theorem 11 (proof, pp. 10-11), Propositions 8, 15, 16 and Theorem 12

import Definitions.hex_5f.hex_b3.Def_TFIMPhaseDiagram_Classical_M11L_G_MB34

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15P TFIMPhaseDiagram.Classical.MF
  TFIMPhaseDiagram.Classical.MI

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
lemma spec_parB {n : ℕ} {inpf : ℕ → ℝ} {len : ℕ} (ω : Tape) (t : ℕ) :
    Spec prog ω t 836 (fun x => Core n inpf len x ∧ Arr n inpf x ∧ Stat n inpf x ∧ PA n inpf x ∧ x.1 9 = Bm n inpf) 41 877
      (fun x => Core n inpf len x ∧ Arr n inpf x ∧ Stat n inpf x ∧ PA n inpf x ∧ PB n inpf x) := by
  have hP : prog = pre70 ++ ((b_parB0c0 ++ b_parB0c1) ++ suf72) := by
    rw [split_parB0c0, suf71]; simp only [List.append_assoc]
  have hstr : ∀ ins ∈ (b_parB0c0 ++ b_parB0c1), straight ins := by
    intro ins hins
    simp only [List.mem_append] at hins
    rcases hins with h0 | h1
    · exact str_parB0c0 ins h0
    · exact str_parB0c1 ins h1
  refine blk hP hstr prelen_parB0c0 (by simp only [List.length_append, len_parB0c0, len_parB0c1]) _ _ _ ?_
  rintro R N ⟨⟨k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, copy, r10, r11, r49, r50, r51⟩, ⟨rowj, r25, r26, r27, ae, flf, zf, fl0⟩, ⟨s34, s35, s36, s37, s38⟩, ⟨a43, a29, a30, a12⟩, r9⟩
  try dsimp only at *
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  simp (config := {maxSteps := 4000000}) (disch := first | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | omega) only [b_parB0c0, b_parB0c1, List.cons_append,
    List.nil_append, runList, stepI, Function.update_self, Function.update_of_ne, k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, r10, r11, r49, r50, r51, r25, r26, r27, s34, s35, s36, s37, s38, a43, a29, a30, a12, r9, ltz_eq]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals try dsimp only
  all_goals try (simp (disch := first | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | omega) only [Function.update_self, Function.update_of_ne, k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, r10, r11, r49, r50, r51, r25, r26, r27, s34, s35, s36, s37, s38, a43, a29, a30, a12, r9, ltz_eq]; done)
  all_goals try (intro a ha; simp (disch := first | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | omega) only [Function.update_of_ne]; first | exact copy a ha | exact rowj a ha | exact ae a ha | exact flf a ha | exact zf a ha | exact fl0 a ha)
  all_goals try (simp (disch := first | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | omega) only [Function.update_self, Function.update_of_ne, k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, r10, r11, r49, r50, r51, r25, r26, r27, s34, s35, s36, s37, s38, a43, a29, a30, a12, r9, ltz_eq, Mv, bwv, MSv, msx, ceilg, Lr] <;> (first | rfl | ring1 | omega))

end TFIMPhaseDiagram.Classical.M11


