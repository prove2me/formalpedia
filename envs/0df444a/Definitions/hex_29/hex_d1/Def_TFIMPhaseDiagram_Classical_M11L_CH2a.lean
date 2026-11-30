-- Prove2me | Definitions.hex_29.hex_d1.Def_TFIMPhaseDiagram_Classical_M11L_CH2a
-- name    : TFIMPhaseDiagram_Classical_M11L_CH2a
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T04:43:21.394202+00:00
-- url     : https://prove2.me/theorems/29d17b44-8e59-5407-bd08-19aeb51d63e0
-- title:
--   Theorem 11 program verification, module CH2a
-- statement:
--   Library module `CH2a` of the machine-checked verification of the real-RAM program behind Theorem 11 (computational phase diagram of the transverse-field Ising model): the Proposition 15 cycle sampler, the main program, Hoare-style step-exact specifications of its blocks and loops, the law of the block-Glauber chain it runs, and the probabilistic accuracy analysis. The module consists of definitions and fully proved supporting lemmas; it states no open problems.
-- source:
--   A computational phase diagram for the transverse field Ising model, Theorem 11 (proof, pp. 10-11), Propositions 8, 15, 16 and Theorem 12

import Definitions.hex_f2.hex_60.Def_TFIMPhaseDiagram_Classical_M11L_G_MXCH

set_option autoImplicit false
set_option linter.unusedSimpArgs false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15P TFIMPhaseDiagram.Classical.MF
  TFIMPhaseDiagram.Classical.MI

section CH2
variable (n : ℕ) (inpf : ℕ → ℝ)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
lemma spec_c0 {len cfp : ℕ} {sc : ℝ} {ret : ℕ} {x0 : Regs} (hx0 : ChainPre n inpf len cfp sc ret x0)
    (ω : Tape) (tb j : ℕ) (X : ℕ → ℕ → ℝ) :
    Spec prog ω tb 1356 (Cpre n inpf x0 X j) 40 1396 (fun x => Cpre n inpf x0 X j x ∧
      x.1 2 = (if j < n then (j : ℝ) else (ω tb).2 * n) ∧ x.1 9 = (n : ℝ) - 1 ∧
      x.1 7 = |(if j < n then (j : ℝ) else (ω tb).2 * n) - ((n : ℝ) - 1)| ∧ x.1 15 = suv n sc j) := by
  refine blk split_chb0c0 str_chb0c0 prelen_chb0c0 len_chb0c0 _ _ _ ?_
  rintro R N ⟨hfr, h57, h2, h3, hrows⟩
  obtain ⟨g26, g27, g35, g38, g39, g40, g41, g42, g49, g67, g68, g70, g71, g79, g80, g81, rowx, rowj, g14, g28,
    jf, ae, hm, zf, cf⟩ := gf_of n inpf hx0 hfr
  dsimp only at *
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  simp (config := {maxSteps := 4000000}) (disch := first | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | omega) only [b_chb0c0, List.cons_append, List.nil_append,
    runList, stepI, Function.update_self, Function.update_of_ne, h57, h2, h3, g26, g14, g28, ltz_eq, abs_eq']
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · refine FrCh.trans n inpf hfr ⟨fun r hr => ?_, fun r hr => ?_⟩
    · unfold chModN at hr; dsimp only; simp (disch := first | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | omega) only [Function.update_of_ne]
    · unfold chModR at hr; dsimp only; simp (disch := first | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | omega) only [Function.update_of_ne]
  all_goals try trivial
  · intro a ha k hk; dsimp only; simp (disch := first | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | omega) only [Function.update_of_ne]; exact hrows a ha k hk
  all_goals have hiff : ((j:ℝ) - (n:ℝ) < 0) ↔ j < n := by rw [sub_neg]; exact Nat.cast_lt
  all_goals try unfold suv
  all_goals simp only [hiff]
  all_goals split_ifs <;> first | ring1 | (congr 1; ring1)

end CH2
end TFIMPhaseDiagram.Classical.M11


