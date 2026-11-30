-- Prove2me | Definitions.hex_92.hex_21.Def_TFIMPhaseDiagram_Classical_M11L_MB3b22
-- name    : TFIMPhaseDiagram_Classical_M11L_MB3b22
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T01:10:31.529193+00:00
-- url     : https://prove2.me/theorems/92216358-48e5-547c-b2a3-910212a2cd52
-- title:
--   Theorem 11 program verification, module MB3b22
-- statement:
--   Library module `MB3b22` of the machine-checked verification of the real-RAM program behind Theorem 11 (computational phase diagram of the transverse-field Ising model): the Proposition 15 cycle sampler, the main program, Hoare-style step-exact specifications of its blocks and loops, the law of the block-Glauber chain it runs, and the probabilistic accuracy analysis. The module consists of definitions and fully proved supporting lemmas; it states no open problems.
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

def STVb (n : ℕ) (inpf : ℕ → ℝ) (i : ℕ) (x : Regs) : Prop :=
  x.1 36 = rmax (fun k => |ef n inpf k|) i ∧ x.1 37 = ∑ k ∈ Finset.range i, |ef n inpf k| ∧ x.1 38 = rmax (tcv n inpf) i ∧ x.1 25 = (reim n inpf i).1 ∧ x.1 26 = (reim n inpf i).2

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
lemma stC_stv2 {n : ℕ} {inpf : ℕ → ℝ} {len : ℕ} (ω : Tape) (t i : ℕ) (hi : i < n) :
    ∀ R N, RSInv n inpf len i n (R, N) → STVb n inpf (i + 1) ((runList (b_RSa0c0 ++ (b_RSa0c1 ++ (b_RSa0c2 ++ b_RSa0c3))) ω t ⟨649, R, N⟩).R, (runList (b_RSa0c0 ++ (b_RSa0c1 ++ (b_RSa0c2 ++ b_RSa0c3))) ω t ⟨649, R, N⟩).N) := by
  rintro R N ⟨⟨k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40,
    k70, k71, copy, r10, r11, r49, r50, r51⟩, ⟨k66, k60, rowj, r34, r35, r36, r37, r38, r25, r26, r27, r52, r53, ae,
    flf, zf, fl0⟩, k61, r54⟩
  dsimp only at *
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  have hJ : R (JB n + i * n + i) = Jf n inpf i i := by
    have : i * n + i < n * n := by clear * - hi; nlinarith
    rw [show JB n + i * n + i = INB n + (3 + i * n + i) by omega, copy _ (by omega)]; rfl
  have hC : R (QB n + 1 + i) = cf n inpf i := by
    rw [show QB n + 1 + i = INB n + (QB0 n + 1 + i) by omega, copy _ (by omega)]; rfl
  simp (config := {maxSteps := 4000000}) (disch := first | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | omega) only [b_RSa0c0, b_RSa0c1, b_RSa0c2, b_RSa0c3, List.cons_append, List.nil_append, runList, stepI,
    Function.update_self, Function.update_of_ne, k2, k3, k26, k33, k66, k60, k35, k36, k37, k38, hJ, hC, r54, r34, r38,
    r53, r51, r49, r25, r26, r27, r52, ltz_eq, abs_eq', max_eq']
  unfold STVb
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only
  all_goals try (simp (disch := first | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | omega) only [Function.update_self, Function.update_of_ne, k2, k3, k79, k80, k81, k82,
    k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, k66, k60, k61, r10, r11, r49,
    r50, r51, r34, r35, r36, r37, r38, r25, r26, r27, r52, r53, rmax, reim, sigv]; done)
  all_goals try (simp (disch := first | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | omega) only [Function.update_self, Function.update_of_ne, k2, k3, k79, k80, k81, k82,
    k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, k66, k60, k61, r10, r11, r49,
    r50, r51, r34, r35, r36, r37, r38, r25, r26, r27, r52, r53, rmax, reim, sigv, tcv, yv, zv, flv, negv] <;> (first | rfl | ring1 | omega))
  all_goals try (intro a ha; simp (disch := first | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | omega) only [Function.update_of_ne]; first | exact copy a ha | exact rowj a ha | exact ae a ha)
  all_goals (intro k hk; rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl)
  all_goals try (simp (disch := first | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | omega) only [Function.update_of_ne, k36, k37, k38, k60]; first | exact flf k hk | exact zf k hk | exact fl0 k hk)
  all_goals simp (disch := first | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | omega) only [Function.update_of_ne, Function.update_self, k36, k37, k38, k60, r51, r49]
  all_goals rfl

end TFIMPhaseDiagram.Classical.M11


