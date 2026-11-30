-- Prove2me | Definitions.hex_90.hex_7c.Def_TFIMPhaseDiagram_Classical_M11L_G_MR3
-- name    : TFIMPhaseDiagram_Classical_M11L_G_MR3
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T10:36:34.176454+00:00
-- url     : https://prove2.me/theorems/907c0e93-e6ec-5f58-95b9-b37c9647f899
-- title:
--   Theorem 11 program verification, module G_MR3
-- statement:
--   Library module `G_MR3` of the machine-checked verification of the real-RAM program behind Theorem 11 (computational phase diagram of the transverse-field Ising model): the Proposition 15 cycle sampler, the main program, Hoare-style step-exact specifications of its blocks and loops, the law of the block-Glauber chain it runs, and the probabilistic accuracy analysis. The module consists of definitions and fully proved supporting lemmas; it states no open problems.
-- source:
--   A computational phase diagram for the transverse field Ising model, Theorem 11 (proof, pp. 10-11), Propositions 8, 15, 16 and Theorem 12

import Definitions.hex_91.hex_4d.Def_TFIMPhaseDiagram_Classical_M11L_G_CHMR
section

set_option autoImplicit false
set_option linter.all false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15P TFIMPhaseDiagram.Classical.MF
  TFIMPhaseDiagram.Classical.MI

private lemma hlbL_MR3_1 (n : ℕ) : 3 ≤ QB0 n ∧ 4 ≤ T2 n ∧ 64 ≤ INB n ∧ 67 ≤ JB n ∧ 67 ≤ HBS n ∧ 67 ≤ EBS n ∧ 67 ≤ QB n ∧ 68 ≤ AE n ∧ 68 ≤ FLF n ∧ 68 ≤ FL0 n ∧ 68 ≤ ZF n ∧ 68 ≤ HM n ∧ 68 ≤ XB n := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
lemma spec_dla0 {n : ℕ} {inpf : ℕ → ℝ} {len : ℕ} (ω : Tape) (t : ℕ) (T0 : ℕ) :
    Spec prog ω t 1116 (DInv n inpf len n) 7 1123
      (ELI n inpf len ω T0 0) := by
  refine blk split_DLa0 str_DLa0 prelen_DLa0 (by simp only [List.length_append, len_DLa0]) _ _ _ ?_
  rintro R N ⟨⟨⟨⟨k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, copy, r10, r11, r49, r50, r51⟩, ⟨rowj, r25, r26, r27, ae, flf, zf, fl0⟩, ⟨a43, a29, a30, a12⟩, ⟨b27, b48, b28, b32, b44, b31⟩, ⟨c46, c45, c57⟩, ⟨d48, d49⟩, ⟨e47, e39, e52, e87, e58, e33⟩⟩, ⟨m41, m50, m51, m42, rowx⟩, hm⟩, k60, r21, r22⟩
  try dsimp only at *
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  have hlb := hlbL_MR3_1 n
  simp (config := {maxSteps := 4000000}) (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [b_DLa0, List.cons_append,
    List.nil_append, runList, stepI, Function.update_self, Function.update_of_ne, k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, r10, r11, r49, r50, r51, r25, r26, r27, a43, a29, a30, a12, b27, b48, b28, b32, b44, b31, c46, c45, c57, d48, d49, e47, e39, e52, e87, e58, e33, m41, m50, m51, m42, k60, r21, r22]
  refine ⟨⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try dsimp only
  all_goals try (simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_self, Function.update_of_ne, k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, r10, r11, r49, r50, r51, r25, r26, r27, a43, a29, a30, a12, b27, b48, b28, b32, b44, b31, c46, c45, c57, d48, d49, e47, e39, e52, e87, e58, e33, m41, m50, m51, m42, k60, r21, r22]; done)
  all_goals try (intro a ha; (try simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_of_ne]); first | exact copy a ha | exact rowj a ha | exact ae a ha | exact flf a ha | exact zf a ha | exact fl0 a ha)
  all_goals try (simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_self, Function.update_of_ne, k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, r10, r11, r49, r50, r51, r25, r26, r27, a43, a29, a30, a12, b27, b48, b28, b32, b44, b31, c46, c45, c57, d48, d49, e47, e39, e52, e87, e58, e33, m41, m50, m51, m42, k60, r21, r22, D0v, DFv, ceV, ↓reduceIte] <;> (first | rfl | ring1 | omega))
  all_goals try (intro a ha; (try simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_of_ne]); first | exact rowx a ha | exact hm a ha | exact yi a ha)
  all_goals try (intro h; first | exact g23 h | exact g24 h | (exfalso; omega))

end TFIMPhaseDiagram.Classical.M11

end
end
section

set_option autoImplicit false
set_option linter.all false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15P TFIMPhaseDiagram.Classical.MF
  TFIMPhaseDiagram.Classical.MI

private lemma hlbL_MR3_2 (n : ℕ) : 3 ≤ QB0 n ∧ 4 ≤ T2 n ∧ 64 ≤ INB n ∧ 67 ≤ JB n ∧ 67 ≤ HBS n ∧ 67 ≤ EBS n ∧ 67 ≤ QB n ∧ 68 ≤ AE n ∧ 68 ≤ FLF n ∧ 68 ≤ FL0 n ∧ 68 ≤ ZF n ∧ 68 ≤ HM n ∧ 68 ≤ XB n := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
lemma spec_elb0 {n : ℕ} {inpf : ℕ → ℝ} {len : ℕ} (ω : Tape) (t : ℕ) (T0 : ℕ) (e : ℕ) :
    Spec prog ω t 1125 (ELI n inpf len ω T0 e) 1 1126
      (RHI n inpf len ω T0 e 0) := by
  refine blk split_ELb0 str_ELb0 prelen_ELb0 (by simp only [List.length_append, len_ELb0]) _ _ _ ?_
  rintro R N ⟨⟨⟨⟨⟨k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, copy, r10, r11, r49, r50, r51⟩, ⟨rowj, r25, r26, r27, ae, flf, zf, fl0⟩, ⟨a43, a29, a30, a12⟩, ⟨b27, b48, b28, b32, b44, b31⟩, ⟨c46, c45, c57⟩, ⟨d48, d49⟩, ⟨e47, e39, e52, e87, e58, e33⟩⟩, ⟨m41, m50, m51, m42, rowx⟩, hm⟩, r21, r22⟩, g53, g67, g84, g13, g23, g24⟩
  try dsimp only at *
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  have hlb := hlbL_MR3_2 n
  simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_of_ne, Function.update_self] at k2 k3 k79 k80 k81 k82 k26 k69 k33 k63 k29 k28 k30 k31 k32 k35 k36 k37 k38 k39 k40 k70 k71 rowj a43 b27 b44 c46 c45 d48 d49 e47 e52 e87 m41 m50 m51 m42 rowx
  simp (config := {maxSteps := 4000000}) (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [b_ELb0, List.cons_append,
    List.nil_append, runList, stepI, Function.update_self, Function.update_of_ne, k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, r10, r11, r49, r50, r51, r25, r26, r27, a43, a29, a30, a12, b27, b48, b28, b32, b44, b31, c46, c45, c57, d48, d49, e47, e39, e52, e87, e58, e33, m41, m50, m51, m42, r21, r22, g53, g67, g84, g13]
  refine ⟨⟨⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals try dsimp only
  all_goals try (simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_self, Function.update_of_ne, k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, r10, r11, r49, r50, r51, r25, r26, r27, a43, a29, a30, a12, b27, b48, b28, b32, b44, b31, c46, c45, c57, d48, d49, e47, e39, e52, e87, e58, e33, m41, m50, m51, m42, r21, r22, g53, g67, g84, g13]; done)
  all_goals try (intro a ha; (try simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_of_ne]); first | exact copy a ha | exact rowj a ha | exact ae a ha | exact flf a ha | exact zf a ha | exact fl0 a ha)
  all_goals try (simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_self, Function.update_of_ne, k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, r10, r11, r49, r50, r51, r25, r26, r27, a43, a29, a30, a12, b27, b48, b28, b32, b44, b31, c46, c45, c57, d48, d49, e47, e39, e52, e87, e58, e33, m41, m50, m51, m42, r21, r22, g53, g67, g84, g13, ceV] <;> (first | rfl | ring1 | omega))
  all_goals try (intro a ha; (try simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_of_ne]); first | exact rowx a ha | exact hm a ha | exact yi a ha)
  all_goals try (intro h; first | exact g23 h | exact g24 h | (exfalso; omega))
  all_goals intro a ha; omega

end TFIMPhaseDiagram.Classical.M11

end
end
section

set_option autoImplicit false
set_option linter.all false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15P TFIMPhaseDiagram.Classical.MF
  TFIMPhaseDiagram.Classical.MI

private lemma hlbL_MR3_3 (n : ℕ) : 3 ≤ QB0 n ∧ 4 ≤ T2 n ∧ 64 ≤ INB n ∧ 67 ≤ JB n ∧ 67 ≤ HBS n ∧ 67 ≤ EBS n ∧ 67 ≤ QB n ∧ 68 ≤ AE n ∧ 68 ≤ FLF n ∧ 68 ≤ FL0 n ∧ 68 ≤ ZF n ∧ 68 ≤ HM n ∧ 68 ≤ XB n := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
lemma spec_rhb0 {n : ℕ} {inpf : ℕ → ℝ} {len : ℕ} (ω : Tape) (t : ℕ) (T0 : ℕ) (e rho : ℕ) :
    Spec prog ω t 1128 (RHI n inpf len ω T0 e rho) 4 1132
      (SGI n inpf len ω T0 e rho 0) := by
  refine blk split_RHb0 str_RHb0 prelen_RHb0 (by simp only [List.length_append, len_RHb0]) _ _ _ ?_
  rintro R N ⟨⟨⟨⟨⟨⟨k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, copy, r10, r11, r49, r50, r51⟩, ⟨rowj, r25, r26, r27, ae, flf, zf, fl0⟩, ⟨a43, a29, a30, a12⟩, ⟨b27, b48, b28, b32, b44, b31⟩, ⟨c46, c45, c57⟩, ⟨d48, d49⟩, ⟨e47, e39, e52, e87, e58, e33⟩⟩, ⟨m41, m50, m51, m42, rowx⟩, hm⟩, r21, r22⟩, g53, g67, g84, g13, g23, g24⟩, g54, yi⟩
  try dsimp only at *
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  have hlb := hlbL_MR3_3 n
  simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_of_ne, Function.update_self] at k2 k3 k79 k80 k81 k82 k26 k69 k33 k63 k29 k28 k30 k31 k32 k35 k36 k37 k38 k39 k40 k70 k71 rowj a43 b27 b44 c46 c45 d48 d49 e47 e52 e87 m41 m50 m51 m42 rowx
  simp (config := {maxSteps := 4000000}) (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [b_RHb0, List.cons_append,
    List.nil_append, runList, stepI, Function.update_self, Function.update_of_ne, k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, r10, r11, r49, r50, r51, r25, r26, r27, a43, a29, a30, a12, b27, b48, b28, b32, b44, b31, c46, c45, c57, d48, d49, e47, e39, e52, e87, e58, e33, m41, m50, m51, m42, r21, r22, g53, g67, g84, g13, g54]
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  all_goals try dsimp only
  all_goals try (simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_self, Function.update_of_ne, k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, r10, r11, r49, r50, r51, r25, r26, r27, a43, a29, a30, a12, b27, b48, b28, b32, b44, b31, c46, c45, c57, d48, d49, e47, e39, e52, e87, e58, e33, m41, m50, m51, m42, r21, r22, g53, g67, g84, g13, g54]; done)
  all_goals try (intro a ha; (try simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_of_ne]); first | exact copy a ha | exact rowj a ha | exact ae a ha | exact flf a ha | exact zf a ha | exact fl0 a ha)
  all_goals try (simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_self, Function.update_of_ne, k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, r10, r11, r49, r50, r51, r25, r26, r27, a43, a29, a30, a12, b27, b48, b28, b32, b44, b31, c46, c45, c57, d48, d49, e47, e39, e52, e87, e58, e33, m41, m50, m51, m42, r21, r22, g53, g67, g84, g13, g54, Ypart, Finset.prod_range_zero] <;> (first | rfl | ring1 | omega))
  all_goals try (intro a ha; (try simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_of_ne]); first | exact rowx a ha | exact hm a ha | exact yi a ha)
  all_goals try (intro h; first | exact g23 h | exact g24 h | (exfalso; omega))

end TFIMPhaseDiagram.Classical.M11

end
end
section

set_option autoImplicit false
set_option linter.all false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15P TFIMPhaseDiagram.Classical.MF
  TFIMPhaseDiagram.Classical.MI

private lemma hlbL_MR3_4 (n : ℕ) : 3 ≤ QB0 n ∧ 4 ≤ T2 n ∧ 64 ≤ INB n ∧ 67 ≤ JB n ∧ 67 ≤ HBS n ∧ 67 ≤ EBS n ∧ 67 ≤ QB n ∧ 68 ≤ AE n ∧ 68 ≤ FLF n ∧ 68 ≤ FL0 n ∧ 68 ≤ ZF n ∧ 68 ≤ HM n ∧ 68 ≤ XB n := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
lemma spec_sgb0 {n : ℕ} {inpf : ℕ → ℝ} {len : ℕ} (ω : Tape) (t : ℕ) (T0 : ℕ) (e rho stg : ℕ) :
    Spec prog ω t 1134 (SGI n inpf len ω T0 e rho stg) 13 1147
      (JSI n inpf len ω T0 e rho stg 0) := by
  refine blk split_SGb0 str_SGb0 prelen_SGb0 (by simp only [List.length_append, len_SGb0]) _ _ _ ?_
  rintro R N ⟨⟨⟨⟨⟨⟨⟨k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, copy, r10, r11, r49, r50, r51⟩, ⟨rowj, r25, r26, r27, ae, flf, zf, fl0⟩, ⟨a43, a29, a30, a12⟩, ⟨b27, b48, b28, b32, b44, b31⟩, ⟨c46, c45, c57⟩, ⟨d48, d49⟩, ⟨e47, e39, e52, e87, e58, e33⟩⟩, ⟨m41, m50, m51, m42, rowx⟩, hm⟩, r21, r22⟩, g53, g67, g84, g13, g23, g24⟩, g54, yi⟩, g55, g17⟩
  try dsimp only at *
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  have hlb := hlbL_MR3_4 n
  simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_of_ne, Function.update_self] at k2 k3 k79 k80 k81 k82 k26 k69 k33 k63 k29 k28 k30 k31 k32 k35 k36 k37 k38 k39 k40 k70 k71 rowj a43 b27 b44 c46 c45 d48 d49 e47 e52 e87 m41 m50 m51 m42 rowx
  simp (config := {maxSteps := 4000000}) (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [b_SGb0, List.cons_append,
    List.nil_append, runList, stepI, Function.update_self, Function.update_of_ne, k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, r10, r11, r49, r50, r51, r25, r26, r27, a43, a29, a30, a12, b27, b48, b28, b32, b44, b31, c46, c45, c57, d48, d49, e47, e39, e52, e87, e58, e33, m41, m50, m51, m42, r21, r22, g53, g67, g84, g13, g54, g55, g17]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals try dsimp only
  all_goals try (simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_self, Function.update_of_ne, k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, r10, r11, r49, r50, r51, r25, r26, r27, a43, a29, a30, a12, b27, b48, b28, b32, b44, b31, c46, c45, c57, d48, d49, e47, e39, e52, e87, e58, e33, m41, m50, m51, m42, r21, r22, g53, g67, g84, g13, g54, g55, g17]; done)
  all_goals try (intro a ha; (try simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_of_ne]); first | exact copy a ha | exact rowj a ha | exact ae a ha | exact flf a ha | exact zf a ha | exact fl0 a ha)
  all_goals try (simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_self, Function.update_of_ne, k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, r10, r11, r49, r50, r51, r25, r26, r27, a43, a29, a30, a12, b27, b48, b28, b32, b44, b31, c46, c45, c57, d48, d49, e47, e39, e52, e87, e58, e33, m41, m50, m51, m42, r21, r22, g53, g67, g84, g13, g54, g55, g17, JSsum, Finset.sum_range_zero] <;> (first | rfl | ring1 | omega))
  all_goals try (intro a ha; (try simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_of_ne]); first | exact rowx a ha | exact hm a ha | exact yi a ha)
  all_goals try (intro h; first | exact g23 h | exact g24 h | (exfalso; omega))

end TFIMPhaseDiagram.Classical.M11

end
end
section

set_option autoImplicit false
set_option linter.all false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15P TFIMPhaseDiagram.Classical.MF
  TFIMPhaseDiagram.Classical.MI

private lemma hlbL_MR3_5 (n : ℕ) : 3 ≤ QB0 n ∧ 4 ≤ T2 n ∧ 64 ≤ INB n ∧ 67 ≤ JB n ∧ 67 ≤ HBS n ∧ 67 ≤ EBS n ∧ 67 ≤ QB n ∧ 68 ≤ AE n ∧ 68 ≤ FLF n ∧ 68 ≤ FL0 n ∧ 68 ≤ ZF n ∧ 68 ≤ HM n ∧ 68 ≤ XB n := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
lemma spec_jsb0 {n : ℕ} {inpf : ℕ → ℝ} {len : ℕ} (ω : Tape) (t : ℕ) (T0 : ℕ) (e rho stg js : ℕ) :
    Spec prog ω t 1149 (JSI n inpf len ω T0 e rho stg js) 1 1150
      (fun x => JSI n inpf len ω T0 e rho stg js x ∧ x.2 68 = 0) := by
  refine blk split_JSb0 str_JSb0 prelen_JSb0 (by simp only [List.length_append, len_JSb0]) _ _ _ ?_
  rintro R N ⟨⟨⟨⟨⟨⟨⟨⟨k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, copy, r10, r11, r49, r50, r51⟩, ⟨rowj, r25, r26, r27, ae, flf, zf, fl0⟩, ⟨a43, a29, a30, a12⟩, ⟨b27, b48, b28, b32, b44, b31⟩, ⟨c46, c45, c57⟩, ⟨d48, d49⟩, ⟨e47, e39, e52, e87, e58, e33⟩⟩, ⟨m41, m50, m51, m42, rowx⟩, hm⟩, r21, r22⟩, g53, g67, g84, g13, g23, g24⟩, g54, yi⟩, g55, g17⟩, g14, g56, g16⟩
  try dsimp only at *
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  have hlb := hlbL_MR3_5 n
  simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_of_ne, Function.update_self] at k2 k3 k79 k80 k81 k82 k26 k69 k33 k63 k29 k28 k30 k31 k32 k35 k36 k37 k38 k39 k40 k70 k71 rowj a43 b27 b44 c46 c45 d48 d49 e47 e52 e87 m41 m50 m51 m42 rowx
  simp (config := {maxSteps := 4000000}) (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [b_JSb0, List.cons_append,
    List.nil_append, runList, stepI, Function.update_self, Function.update_of_ne, k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, r10, r11, r49, r50, r51, r25, r26, r27, a43, a29, a30, a12, b27, b48, b28, b32, b44, b31, c46, c45, c57, d48, d49, e47, e39, e52, e87, e58, e33, m41, m50, m51, m42, r21, r22, g53, g67, g84, g13, g54, g55, g17, g14, g56, g16]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  all_goals try dsimp only
  all_goals try (simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_self, Function.update_of_ne, k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, r10, r11, r49, r50, r51, r25, r26, r27, a43, a29, a30, a12, b27, b48, b28, b32, b44, b31, c46, c45, c57, d48, d49, e47, e39, e52, e87, e58, e33, m41, m50, m51, m42, r21, r22, g53, g67, g84, g13, g54, g55, g17, g14, g56, g16]; done)
  all_goals try (intro a ha; (try simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_of_ne]); first | exact copy a ha | exact rowj a ha | exact ae a ha | exact flf a ha | exact zf a ha | exact fl0 a ha)
  all_goals try (simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_self, Function.update_of_ne, k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, r10, r11, r49, r50, r51, r25, r26, r27, a43, a29, a30, a12, b27, b48, b28, b32, b44, b31, c46, c45, c57, d48, d49, e47, e39, e52, e87, e58, e33, m41, m50, m51, m42, r21, r22, g53, g67, g84, g13, g54, g55, g17, g14, g56, g16, JSsum] <;> (first | rfl | ring1 | omega))
  all_goals try (intro a ha; (try simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_of_ne]); first | exact rowx a ha | exact hm a ha | exact yi a ha)
  all_goals try (intro h; first | exact g23 h | exact g24 h | (exfalso; omega))

end TFIMPhaseDiagram.Classical.M11

end
end
section

set_option autoImplicit false
set_option linter.all false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15P TFIMPhaseDiagram.Classical.MF
  TFIMPhaseDiagram.Classical.MI

private lemma hlbL_MR3_6 (n : ℕ) : 3 ≤ QB0 n ∧ 4 ≤ T2 n ∧ 64 ≤ INB n ∧ 67 ≤ JB n ∧ 67 ≤ HBS n ∧ 67 ≤ EBS n ∧ 67 ≤ QB n ∧ 68 ≤ AE n ∧ 68 ≤ FLF n ∧ 68 ≤ FL0 n ∧ 68 ≤ ZF n ∧ 68 ≤ HM n ∧ 68 ≤ XB n := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
lemma spec_cret0 {n : ℕ} {inpf : ℕ → ℝ} {len : ℕ} (ω : Tape) (t : ℕ) (T0 : ℕ) (e rho stg js : ℕ) :
    Spec prog ω t 1151 (fun x => JSI n inpf len ω T0 e rho stg js x ∧ x.1 18 = WcF n inpf ω T0 (idxEL n inpf e rho stg js)) 15 1166
      (JSI n inpf len ω T0 e rho stg (js + 1)) := by
  refine blk split_cret00 str_cret00 prelen_cret00 (by simp only [List.length_append, len_cret00]) _ _ _ ?_
  rintro R N ⟨⟨⟨⟨⟨⟨⟨⟨⟨k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, copy, r10, r11, r49, r50, r51⟩, ⟨rowj, r25, r26, r27, ae, flf, zf, fl0⟩, ⟨a43, a29, a30, a12⟩, ⟨b27, b48, b28, b32, b44, b31⟩, ⟨c46, c45, c57⟩, ⟨d48, d49⟩, ⟨e47, e39, e52, e87, e58, e33⟩⟩, ⟨m41, m50, m51, m42, rowx⟩, hm⟩, r21, r22⟩, g53, g67, g84, g13, g23, g24⟩, g54, yi⟩, g55, g17⟩, g14, g56, g16⟩, g18⟩
  try dsimp only at *
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  have hlb := hlbL_MR3_6 n
  simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_of_ne, Function.update_self] at k2 k3 k79 k80 k81 k82 k26 k69 k33 k63 k29 k28 k30 k31 k32 k35 k36 k37 k38 k39 k40 k70 k71 rowj a43 b27 b44 c46 c45 d48 d49 e47 e52 e87 m41 m50 m51 m42 rowx
  simp (config := {maxSteps := 4000000}) (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [b_cret00, List.cons_append,
    List.nil_append, runList, stepI, Function.update_self, Function.update_of_ne, k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, r10, r11, r49, r50, r51, r25, r26, r27, a43, a29, a30, a12, b27, b48, b28, b32, b44, b31, c46, c45, c57, d48, d49, e47, e39, e52, e87, e58, e33, m41, m50, m51, m42, r21, r22, g53, g67, g84, g13, g54, g55, g17, g14, g56, g16, g18]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals try dsimp only
  all_goals try (simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_self, Function.update_of_ne, k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, r10, r11, r49, r50, r51, r25, r26, r27, a43, a29, a30, a12, b27, b48, b28, b32, b44, b31, c46, c45, c57, d48, d49, e47, e39, e52, e87, e58, e33, m41, m50, m51, m42, r21, r22, g53, g67, g84, g13, g54, g55, g17, g14, g56, g16, g18]; done)
  all_goals try (intro a ha; (try simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_of_ne]); first | exact copy a ha | exact rowj a ha | exact ae a ha | exact flf a ha | exact zf a ha | exact fl0 a ha)
  all_goals try (simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_self, Function.update_of_ne, k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, r10, r11, r49, r50, r51, r25, r26, r27, a43, a29, a30, a12, b27, b48, b28, b32, b44, b31, c46, c45, c57, d48, d49, e47, e39, e52, e87, e58, e33, m41, m50, m51, m42, r21, r22, g53, g67, g84, g13, g54, g55, g17, g14, g56, g16, g18, JSsum, Finset.sum_range_succ] <;> (first | rfl | ring1 | omega))
  all_goals try (intro a ha; (try simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_of_ne]); first | exact rowx a ha | exact hm a ha | exact yi a ha)
  all_goals try (intro h; first | exact g23 h | exact g24 h | (exfalso; omega))

end TFIMPhaseDiagram.Classical.M11

end
end
section

set_option autoImplicit false
set_option linter.all false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15P TFIMPhaseDiagram.Classical.MF
  TFIMPhaseDiagram.Classical.MI

private lemma hlbL_MR3_7 (n : ℕ) : 3 ≤ QB0 n ∧ 4 ≤ T2 n ∧ 64 ≤ INB n ∧ 67 ≤ JB n ∧ 67 ≤ HBS n ∧ 67 ≤ EBS n ∧ 67 ≤ QB n ∧ 68 ≤ AE n ∧ 68 ≤ FLF n ∧ 68 ≤ FL0 n ∧ 68 ≤ ZF n ∧ 68 ≤ HM n ∧ 68 ≤ XB n := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
lemma spec_jsa0 {n : ℕ} {inpf : ℕ → ℝ} {len : ℕ} (ω : Tape) (t : ℕ) (T0 : ℕ) (e rho stg : ℕ) :
    Spec prog ω t 1167 (JSI n inpf len ω T0 e rho stg (MSv n inpf)) 11 1178
      (SGI n inpf len ω T0 e rho (stg + 1)) := by
  refine blk split_JSa0 str_JSa0 prelen_JSa0 (by simp only [List.length_append, len_JSa0]) _ _ _ ?_
  rintro R N ⟨⟨⟨⟨⟨⟨⟨⟨k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, copy, r10, r11, r49, r50, r51⟩, ⟨rowj, r25, r26, r27, ae, flf, zf, fl0⟩, ⟨a43, a29, a30, a12⟩, ⟨b27, b48, b28, b32, b44, b31⟩, ⟨c46, c45, c57⟩, ⟨d48, d49⟩, ⟨e47, e39, e52, e87, e58, e33⟩⟩, ⟨m41, m50, m51, m42, rowx⟩, hm⟩, r21, r22⟩, g53, g67, g84, g13, g23, g24⟩, g54, yi⟩, g55, g17⟩, g14, g56, g16⟩
  try dsimp only at *
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  have hlb := hlbL_MR3_7 n
  simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_of_ne, Function.update_self] at k2 k3 k79 k80 k81 k82 k26 k69 k33 k63 k29 k28 k30 k31 k32 k35 k36 k37 k38 k39 k40 k70 k71 rowj a43 b27 b44 c46 c45 d48 d49 e47 e52 e87 m41 m50 m51 m42 rowx
  simp (config := {maxSteps := 4000000}) (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [b_JSa0, List.cons_append,
    List.nil_append, runList, stepI, Function.update_self, Function.update_of_ne, k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, r10, r11, r49, r50, r51, r25, r26, r27, a43, a29, a30, a12, b27, b48, b28, b32, b44, b31, c46, c45, c57, d48, d49, e47, e39, e52, e87, e58, e33, m41, m50, m51, m42, r21, r22, g53, g67, g84, g13, g54, g55, g17, g14, g56, g16]
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  all_goals try dsimp only
  all_goals try (simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_self, Function.update_of_ne, k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, r10, r11, r49, r50, r51, r25, r26, r27, a43, a29, a30, a12, b27, b48, b28, b32, b44, b31, c46, c45, c57, d48, d49, e47, e39, e52, e87, e58, e33, m41, m50, m51, m42, r21, r22, g53, g67, g84, g13, g54, g55, g17, g14, g56, g16]; done)
  all_goals try (intro a ha; (try simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_of_ne]); first | exact copy a ha | exact rowj a ha | exact ae a ha | exact flf a ha | exact zf a ha | exact fl0 a ha)
  all_goals try (simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_self, Function.update_of_ne, k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, r10, r11, r49, r50, r51, r25, r26, r27, a43, a29, a30, a12, b27, b48, b28, b32, b44, b31, c46, c45, c57, d48, d49, e47, e39, e52, e87, e58, e33, m41, m50, m51, m42, r21, r22, g53, g67, g84, g13, g54, g55, g17, g14, g56, g16, Ypart, JSsum, Finset.prod_range_succ] <;> (first | rfl | ring1 | omega))
  all_goals try (intro a ha; (try simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_of_ne]); first | exact rowx a ha | exact hm a ha | exact yi a ha)
  all_goals try (intro h; first | exact g23 h | exact g24 h | (exfalso; omega))

end TFIMPhaseDiagram.Classical.M11

end
end
section

set_option autoImplicit false
set_option linter.all false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15P TFIMPhaseDiagram.Classical.MF
  TFIMPhaseDiagram.Classical.MI

private lemma hlbL_MR3_8 (n : ℕ) : 3 ≤ QB0 n ∧ 4 ≤ T2 n ∧ 64 ≤ INB n ∧ 67 ≤ JB n ∧ 67 ≤ HBS n ∧ 67 ≤ EBS n ∧ 67 ≤ QB n ∧ 68 ≤ AE n ∧ 68 ≤ FLF n ∧ 68 ≤ FL0 n ∧ 68 ≤ ZF n ∧ 68 ≤ HM n ∧ 68 ≤ XB n := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
lemma spec_sga0 {n : ℕ} {inpf : ℕ → ℝ} {len : ℕ} (ω : Tape) (t : ℕ) (T0 : ℕ) (e rho : ℕ) :
    Spec prog ω t 1179 (SGI n inpf len ω T0 e rho (LLv n inpf)) 5 1184
      (RHI n inpf len ω T0 e (rho + 1)) := by
  refine blk split_SGa0 str_SGa0 prelen_SGa0 (by simp only [List.length_append, len_SGa0]) _ _ _ ?_
  rintro R N ⟨⟨⟨⟨⟨⟨⟨k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, copy, r10, r11, r49, r50, r51⟩, ⟨rowj, r25, r26, r27, ae, flf, zf, fl0⟩, ⟨a43, a29, a30, a12⟩, ⟨b27, b48, b28, b32, b44, b31⟩, ⟨c46, c45, c57⟩, ⟨d48, d49⟩, ⟨e47, e39, e52, e87, e58, e33⟩⟩, ⟨m41, m50, m51, m42, rowx⟩, hm⟩, r21, r22⟩, g53, g67, g84, g13, g23, g24⟩, g54, yi⟩, g55, g17⟩
  try dsimp only at *
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  have hlb := hlbL_MR3_8 n
  simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_of_ne, Function.update_self] at k2 k3 k79 k80 k81 k82 k26 k69 k33 k63 k29 k28 k30 k31 k32 k35 k36 k37 k38 k39 k40 k70 k71 rowj a43 b27 b44 c46 c45 d48 d49 e47 e52 e87 m41 m50 m51 m42 rowx
  simp (config := {maxSteps := 4000000}) (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [b_SGa0, List.cons_append,
    List.nil_append, runList, stepI, Function.update_self, Function.update_of_ne, k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, r10, r11, r49, r50, r51, r25, r26, r27, a43, a29, a30, a12, b27, b48, b28, b32, b44, b31, c46, c45, c57, d48, d49, e47, e39, e52, e87, e58, e33, m41, m50, m51, m42, r21, r22, g53, g67, g84, g13, g54, g55, g17]
  refine ⟨⟨⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals try dsimp only
  all_goals try (simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_self, Function.update_of_ne, k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, r10, r11, r49, r50, r51, r25, r26, r27, a43, a29, a30, a12, b27, b48, b28, b32, b44, b31, c46, c45, c57, d48, d49, e47, e39, e52, e87, e58, e33, m41, m50, m51, m42, r21, r22, g53, g67, g84, g13, g54, g55, g17]; done)
  all_goals try (intro a ha; (try simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_of_ne]); first | exact copy a ha | exact rowj a ha | exact ae a ha | exact flf a ha | exact zf a ha | exact fl0 a ha)
  all_goals try (simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_self, Function.update_of_ne, k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, r10, r11, r49, r50, r51, r25, r26, r27, a43, a29, a30, a12, b27, b48, b28, b32, b44, b31, c46, c45, c57, d48, d49, e47, e39, e52, e87, e58, e33, m41, m50, m51, m42, r21, r22, g53, g67, g84, g13, g54, g55, g17, Yv, Ypart] <;> (first | rfl | ring1 | omega))
  all_goals try (intro a ha; (try simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_of_ne]); first | exact rowx a ha | exact hm a ha | exact yi a ha)
  all_goals try (intro h; first | exact g23 h | exact g24 h | (exfalso; omega))
  all_goals intro a ha
  all_goals rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha | ha
  all_goals try (subst ha; simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_self, Function.update_of_ne]; try (first | rfl | (rw [g17]; rfl)); done)
  all_goals simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_of_ne]; exact yi a ha

end TFIMPhaseDiagram.Classical.M11

end
end
section

set_option autoImplicit false
set_option linter.all false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15P TFIMPhaseDiagram.Classical.MF
  TFIMPhaseDiagram.Classical.MI

private lemma hlbL_MR2 (n : ℕ) : 3 ≤ QB0 n ∧ 4 ≤ T2 n ∧ 64 ≤ INB n ∧ 67 ≤ JB n ∧ 67 ≤ HBS n ∧ 67 ≤ EBS n ∧ 67 ≤ QB n ∧ 68 ≤ AE n ∧ 68 ≤ FLF n ∧ 68 ≤ FL0 n ∧ 68 ≤ ZF n ∧ 68 ≤ HM n ∧ 68 ≤ XB n := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

section Fr
variable {n : ℕ} {inpf : ℕ → ℝ} {x0 x : Regs}
lemma frN (hfr : FrCh n inpf x0 x) (r : ℕ) (h : 26 ≤ r) (h1 : r < 57 ∨ (66 < r ∧ r < 72) ∨ 78 < r) :
    x.2 r = x0.2 r := hfr.1 r (by unfold chModN; omega)
lemma frR_low (hfr : FrCh n inpf x0 x) (r : ℕ) (h1 : 10 ≤ r) (h2 : r < XB n)
    (hne : r ≠ 15 ∧ r ≠ 18 ∧ r ≠ 19 ∧ r ≠ 55 ∧ r ≠ 59) : x.1 r = x0.1 r :=
  hfr.2 r (by unfold chModR; omega)
lemma frR_mid (hfr : FrCh n inpf x0 x) (r : ℕ) (h1 : XB n + n * Mv n inpf + Mv n inpf ≤ r)
    (h2 : r < XB n + n * Mv n inpf + Mv n inpf + RRv n inpf + RRv n inpf + (NBKv n inpf + 1)) :
    x.1 r = x0.1 r := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  have hlb := hlbL_MR2 n
  exact hfr.2 r (by unfold chModR; omega)
lemma frR_c (hfr : FrCh n inpf x0 x) (r : ℕ)
    (hr : 10 ≤ r ∧ r ≤ 63 ∧ r ≠ 15 ∧ r ≠ 18 ∧ r ≠ 19 ∧ r ≠ 55 ∧ r ≠ 59) : x.1 r = x0.1 r := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  have hlb := hlbL_MR2 n
  exact frR_low hfr r hr.1 (by omega) (by omega)
lemma frR_arr (hfr : FrCh n inpf x0 x) (B a : ℕ) (hB : B = INB n ∨ B = AE n ∨ B = FLF n ∨ B = FL0 n ∨ B = ZF n ∨ B = HM n)
    (ha : a < n ∨ (B = INB n ∧ a < T2 n)) : x.1 (B + a) = x0.1 (B + a) := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  have hlb := hlbL_MR2 n
  exact frR_low hfr _ (by omega) (by omega) (by omega)
lemma frN_100 (hfr : FrCh n inpf x0 x) (b : ℕ) : x.2 (100 + b) = x0.2 (100 + b) :=
  frN hfr _ (by omega) (by omega)
end Fr

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
lemma hm2_fr {n : ℕ} {inpf : ℕ → ℝ} {len : ℕ} (x0 x : Regs) (h : HM2' n inpf len x0) (hfr : FrCh n inpf x0 x)
    (p2 : x.2 2 = 1) (p3 : x.2 3 = 0) : HM2' n inpf len x := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  have hlb := hlbL_MR2 n
  unfold HM2' HM2 at *
  obtain ⟨⟨⟨k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, copy, r10, r11, r49, r50, r51⟩, ⟨rowj, r25, r26, r27, ae, flf, zf, fl0⟩, ⟨a43, a29, a30, a12⟩, ⟨b27, b48, b28, b32, b44, b31⟩, ⟨c46, c45, c57⟩, ⟨d48, d49⟩, ⟨e47, e39, e52, e87, e58, e33⟩⟩, ⟨m41, m50, m51, m42, rowx⟩, hm⟩ := h
  dsimp only at *
  simp (disch := omega) only [Function.update_of_ne] at k2 k3 k79 k80 k81 k82 k26 k69 k33 k63 k29 k28 k30 k31 k32 k35 k36 k37 k38 k39 k40 k70 k71 rowj a43 b27 b44 c46 c45 d48 d49 e47 e52 e87 m41 m50 m51 m42 rowx
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · try dsimp only
    simp (disch := omega) only [Function.update_of_ne]; exact p2
  · try dsimp only
    simp (disch := omega) only [Function.update_of_ne]; exact p3
  · try dsimp only
    simp (disch := omega) only [Function.update_of_ne]; exact (frN hfr 79 (by norm_num) (by norm_num)).trans k79
  · try dsimp only
    simp (disch := omega) only [Function.update_of_ne]; exact (frN hfr 80 (by norm_num) (by norm_num)).trans k80
  · try dsimp only
    simp (disch := omega) only [Function.update_of_ne]; exact (frN hfr 81 (by norm_num) (by norm_num)).trans k81
  · try dsimp only
    simp (disch := omega) only [Function.update_of_ne]; exact (frN hfr 82 (by norm_num) (by norm_num)).trans k82
  · try dsimp only
    simp (disch := omega) only [Function.update_of_ne]; exact (frN hfr 26 (by norm_num) (by norm_num)).trans k26
  · try dsimp only
    simp (disch := omega) only [Function.update_of_ne]; exact (frN hfr 69 (by norm_num) (by norm_num)).trans k69
  · try dsimp only
    simp (disch := omega) only [Function.update_of_ne]; exact (frN hfr 33 (by norm_num) (by norm_num)).trans k33
  · try dsimp only
    simp only [Function.update_self]
  · try dsimp only
    simp (disch := omega) only [Function.update_of_ne]; exact (frN hfr 29 (by norm_num) (by norm_num)).trans k29
  · try dsimp only
    simp (disch := omega) only [Function.update_of_ne]; exact (frN hfr 28 (by norm_num) (by norm_num)).trans k28
  · try dsimp only
    simp (disch := omega) only [Function.update_of_ne]; exact (frN hfr 30 (by norm_num) (by norm_num)).trans k30
  · try dsimp only
    simp (disch := omega) only [Function.update_of_ne]; exact (frN hfr 31 (by norm_num) (by norm_num)).trans k31
  · try dsimp only
    simp (disch := omega) only [Function.update_of_ne]; exact (frN hfr 32 (by norm_num) (by norm_num)).trans k32
  · try dsimp only
    simp (disch := omega) only [Function.update_of_ne]; exact (frN hfr 35 (by norm_num) (by norm_num)).trans k35
  · try dsimp only
    simp (disch := omega) only [Function.update_of_ne]; exact (frN hfr 36 (by norm_num) (by norm_num)).trans k36
  · try dsimp only
    simp (disch := omega) only [Function.update_of_ne]; exact (frN hfr 37 (by norm_num) (by norm_num)).trans k37
  · try dsimp only
    simp (disch := omega) only [Function.update_of_ne]; exact (frN hfr 38 (by norm_num) (by norm_num)).trans k38
  · try dsimp only
    simp (disch := omega) only [Function.update_of_ne]; exact (frN hfr 39 (by norm_num) (by norm_num)).trans k39
  · try dsimp only
    simp (disch := omega) only [Function.update_of_ne]; exact (frN hfr 40 (by norm_num) (by norm_num)).trans k40
  · try dsimp only
    simp (disch := omega) only [Function.update_of_ne]; exact (frN hfr 70 (by norm_num) (by norm_num)).trans k70
  · try dsimp only
    simp (disch := omega) only [Function.update_of_ne]; exact (frN hfr 71 (by norm_num) (by norm_num)).trans k71
  · try dsimp only
    intro a ha; exact (frR_arr hfr _ a (Or.inl rfl) (Or.inr ⟨rfl, ha⟩)).trans (copy a ha)
  · try dsimp only
    exact (frR_c hfr 10 (by norm_num)).trans r10
  · try dsimp only
    exact (frR_c hfr 11 (by norm_num)).trans r11
  · try dsimp only
    exact (frR_c hfr 49 (by norm_num)).trans r49
  · try dsimp only
    exact (frR_c hfr 50 (by norm_num)).trans r50
  · try dsimp only
    exact (frR_c hfr 51 (by norm_num)).trans r51
  · try dsimp only
    intro a ha; simp (disch := omega) only [Function.update_of_ne]; rw [Nat.add_assoc]; exact (frN_100 hfr _).trans (by rw [← Nat.add_assoc]; exact rowj a ha)
  · try dsimp only
    exact (frR_c hfr 25 (by norm_num)).trans r25
  · try dsimp only
    exact (frR_c hfr 26 (by norm_num)).trans r26
  · try dsimp only
    exact (frR_c hfr 27 (by norm_num)).trans r27
  · try dsimp only
    intro a ha; exact (frR_arr hfr _ a (Or.inr (Or.inl rfl)) (Or.inl ha)).trans (ae a ha)
  · try dsimp only
    intro a ha; exact (frR_arr hfr _ a (Or.inr (Or.inr (Or.inl rfl))) (Or.inl ha)).trans (flf a ha)
  · try dsimp only
    intro a ha; exact (frR_arr hfr _ a (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (Or.inl ha)).trans (zf a ha)
  · try dsimp only
    intro a ha; exact (frR_arr hfr _ a (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (Or.inl ha)).trans (fl0 a ha)
  · try dsimp only
    simp (disch := omega) only [Function.update_of_ne]; exact (frN hfr 43 (by norm_num) (by norm_num)).trans a43
  · try dsimp only
    exact (frR_c hfr 29 (by norm_num)).trans a29
  · try dsimp only
    exact (frR_c hfr 30 (by norm_num)).trans a30
  · try dsimp only
    exact (frR_c hfr 12 (by norm_num)).trans a12
  · try dsimp only
    simp (disch := omega) only [Function.update_of_ne]; exact (frN hfr 27 (by norm_num) (by norm_num)).trans b27
  · try dsimp only
    exact (frR_c hfr 48 (by norm_num)).trans b48
  · try dsimp only
    exact (frR_c hfr 28 (by norm_num)).trans b28
  · try dsimp only
    exact (frR_c hfr 32 (by norm_num)).trans b32
  · try dsimp only
    simp (disch := omega) only [Function.update_of_ne]; exact (frN hfr 44 (by norm_num) (by norm_num)).trans b44
  · try dsimp only
    exact (frR_c hfr 31 (by norm_num)).trans b31
  · try dsimp only
    simp (disch := omega) only [Function.update_of_ne]; exact (frN hfr 46 (by norm_num) (by norm_num)).trans c46
  · try dsimp only
    simp (disch := omega) only [Function.update_of_ne]; exact (frN hfr 45 (by norm_num) (by norm_num)).trans c45
  · try dsimp only
    exact (frR_c hfr 57 (by norm_num)).trans c57
  · try dsimp only
    simp (disch := omega) only [Function.update_of_ne]; exact (frN hfr 48 (by norm_num) (by norm_num)).trans d48
  · try dsimp only
    simp (disch := omega) only [Function.update_of_ne]; exact (frN hfr 49 (by norm_num) (by norm_num)).trans d49
  · try dsimp only
    simp (disch := omega) only [Function.update_of_ne]; exact (frN hfr 47 (by norm_num) (by norm_num)).trans e47
  · try dsimp only
    exact (frR_c hfr 39 (by norm_num)).trans e39
  · try dsimp only
    simp (disch := omega) only [Function.update_of_ne]; exact (frN hfr 52 (by norm_num) (by norm_num)).trans e52
  · try dsimp only
    simp (disch := omega) only [Function.update_of_ne]; exact (frN hfr 87 (by norm_num) (by norm_num)).trans e87
  · try dsimp only
    exact (frR_c hfr 58 (by norm_num)).trans e58
  · try dsimp only
    exact (frR_c hfr 33 (by norm_num)).trans e33
  · try dsimp only
    simp (disch := omega) only [Function.update_of_ne]; exact (frN hfr 41 (by norm_num) (by norm_num)).trans m41
  · try dsimp only
    simp (disch := omega) only [Function.update_of_ne]; exact (frN hfr 50 (by norm_num) (by norm_num)).trans m50
  · try dsimp only
    simp (disch := omega) only [Function.update_of_ne]; exact (frN hfr 51 (by norm_num) (by norm_num)).trans m51
  · try dsimp only
    simp (disch := omega) only [Function.update_of_ne]; exact (frN hfr 42 (by norm_num) (by norm_num)).trans m42
  · try dsimp only
    intro a ha; simp (disch := omega) only [Function.update_of_ne]; exact (frN_100 hfr _).trans (rowx a ha)
  · try dsimp only
    intro a ha; exact (frR_arr hfr _ a (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) (Or.inl ha)).trans (hm a ha)

lemma gb_fr {n : ℕ} {inpf : ℕ → ℝ} {len : ℕ} (x0 x : Regs) (h : Gb n inpf len x0) (hfr : FrCh n inpf x0 x)
    (p2 : x.2 2 = 1) (p3 : x.2 3 = 0) : Gb n inpf len x := by
  refine ⟨hm2_fr x0 x h.1 hfr p2 p3, ?_, ?_⟩
  · obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
    rw [frR_c hfr 21 (by norm_num)]; exact h.2.1
  · obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
    rw [frR_c hfr 22 (by norm_num)]; exact h.2.2

end TFIMPhaseDiagram.Classical.M11

end
end
section

set_option autoImplicit false
set_option linter.all false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15P TFIMPhaseDiagram.Classical.MF
  TFIMPhaseDiagram.Classical.MI

lemma idx_facts (n : ℕ) (inpf : ℕ → ℝ) (e rho stg js : ℕ) (he : e < 2) (hrho : rho < RRv n inpf)
    (hstg : stg < LLv n inpf) (hjs : js < MSv n inpf) :
    idxEL n inpf e rho stg js < NEL n inpf ∧ elE n inpf (idxEL n inpf e rho stg js) = e ∧
    elRho n inpf (idxEL n inpf e rho stg js) = rho ∧ elStg n inpf (idxEL n inpf e rho stg js) = stg ∧
    elJs n inpf (idxEL n inpf e rho stg js) = js := by
  unfold idxEL NEL elE elRho elStg elJs
  set R := RRv n inpf; set L := LLv n inpf; set S := MSv n inpf
  have hS : 0 < S := by omega
  have hL : 0 < L := by omega
  have hR : 0 < R := by omega
  have h1 : (((e * R + rho) * L + stg) * S + js) / S = (e * R + rho) * L + stg := by
    rw [Nat.add_div_of_dvd_right (Dvd.intro_left _ rfl), Nat.mul_div_cancel _ hS, Nat.div_eq_of_lt hjs, add_zero]
  have h2 : ((e * R + rho) * L + stg) / L = e * R + rho := by
    rw [Nat.add_div_of_dvd_right (Dvd.intro_left _ rfl), Nat.mul_div_cancel _ hL, Nat.div_eq_of_lt hstg, add_zero]
  have h3 : (e * R + rho) / R = e := by
    rw [Nat.add_div_of_dvd_right (Dvd.intro_left _ rfl), Nat.mul_div_cancel _ hR, Nat.div_eq_of_lt hrho, add_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : ((e * R + rho) * L + stg) * S + js < ((e * R + rho) * L + stg + 1) * S := by nlinarith
    have : (e * R + rho) * L + stg + 1 ≤ (e * R + rho + 1) * L := by nlinarith
    have : e * R + rho + 1 ≤ (e + 1) * R := by nlinarith
    have : (e + 1) ≤ 2 := by omega
    calc _ < ((e * R + rho) * L + stg + 1) * S := by assumption
      _ ≤ (e * R + rho + 1) * L * S := Nat.mul_le_mul_right _ (by assumption)
      _ ≤ (e + 1) * R * L * S := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by assumption))
      _ ≤ 2 * R * L * S := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by assumption)))
      _ = 2 * (R * (L * S)) := by ring
  · rw [show R * (L * S) = S * L * R by ring, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h1, h2, h3]
  · rw [h1, h2, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hrho]
  · rw [h1, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hstg]
  · rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hjs]

lemma idx_digits (n : ℕ) (inpf : ℕ → ℝ) (c : ℕ) (h : c < NEL n inpf) :
    elE n inpf c < 2 ∧ elRho n inpf c < RRv n inpf ∧ elStg n inpf c < LLv n inpf ∧ elJs n inpf c < MSv n inpf ∧
    c = idxEL n inpf (elE n inpf c) (elRho n inpf c) (elStg n inpf c) (elJs n inpf c) := by
  unfold NEL at h
  unfold idxEL elE elRho elStg elJs
  have hS : 0 < MSv n inpf := Nat.pos_of_ne_zero (by intro h0; rw [h0] at h; simp at h)
  have hL : 0 < LLv n inpf := Nat.pos_of_ne_zero (by intro h0; rw [h0] at h; simp at h)
  have hR : 0 < RRv n inpf := Nat.pos_of_ne_zero (by intro h0; rw [h0] at h; simp at h)
  have he : c / (RRv n inpf * (LLv n inpf * MSv n inpf)) = c / MSv n inpf / LLv n inpf / RRv n inpf := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]; congr 1; ring
  have hlt : c / (RRv n inpf * (LLv n inpf * MSv n inpf)) < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]; linarith
  rw [he] at hlt ⊢
  have h1 := Nat.div_add_mod c (MSv n inpf)
  have h2 := Nat.div_add_mod (c / MSv n inpf) (LLv n inpf)
  have h3 := Nat.div_add_mod (c / MSv n inpf / LLv n inpf) (RRv n inpf)
  refine ⟨hlt, Nat.mod_lt _ hR, Nat.mod_lt _ hL, Nat.mod_lt _ hS, ?_⟩
  generalize c / MSv n inpf / LLv n inpf / RRv n inpf = q3 at h3 ⊢
  generalize c / MSv n inpf / LLv n inpf % RRv n inpf = r2 at h3 ⊢
  generalize c / MSv n inpf / LLv n inpf = q2 at h2 h3 ⊢
  generalize c / MSv n inpf % LLv n inpf = r1 at h2 ⊢
  generalize c / MSv n inpf = q1 at h1 h2 ⊢
  generalize c % MSv n inpf = r0 at h1 ⊢
  subst h1; subst h2; subst h3; ring

lemma τC_el (n : ℕ) (inpf : ℕ → ℝ) (T0 e rho stg js : ℕ) (he : e < 2) (hrho : rho < RRv n inpf)
    (hstg : stg < LLv n inpf) (hjs : js < MSv n inpf) :
    τC n inpf T0 (idxEL n inpf e rho stg js) = τEL n inpf T0 e rho stg js := by
  obtain ⟨hlt, a1, a2, a3, a4⟩ := idx_facts n inpf e rho stg js he hrho hstg hjs
  rw [τC, if_pos hlt, a1, a2, a3, a4]

set_option maxHeartbeats 4000000 in

lemma τC_gap (n : ℕ) (inpf : ℕ → ℝ) (T0 c : ℕ) : τC n inpf T0 c + Tch n inpf + 1 ≤ τC n inpf T0 (c + 1) := by
  have hD : TbJS n inpf = Tch n inpf + 18 := rfl
  have hSg : TbSG n inpf = 27 + MSv n inpf * (1 + TbJS n inpf) := by unfold TbSG TJS; ring
  have hB : TbRH n inpf = 12 + LLv n inpf * (1 + TbSG n inpf) := by unfold TbRH TSG; ring
  have hA : TbEL n inpf = 30 + RRv n inpf * (1 + TbRH n inpf) + TBZ n inpf + TBC n inpf + TSC n inpf := by
    unfold TbEL TRH; ring
  have hM : TbMN n inpf = Tch n inpf + 24 := by unfold TbMN; ring
  have hTEL : TEL n inpf = 4 + 2 * TbEL n inpf := by unfold TEL; ring
  by_cases hc : c < NEL n inpf
  · obtain ⟨he, hrho, hstg, hjs, hcd⟩ := idx_digits n inpf c hc
    rw [τC, if_pos hc]
    generalize elE n inpf c = e at he hcd ⊢
    generalize elRho n inpf c = rho at hrho hcd ⊢
    generalize elStg n inpf c = stg at hstg hcd ⊢
    generalize elJs n inpf c = js at hjs hcd ⊢
    subst hcd
    unfold τEL tJS tSG tRH
    rcases Nat.lt_or_ge (js + 1) (MSv n inpf) with h1 | h1
    · rw [show idxEL n inpf e rho stg js + 1 = idxEL n inpf e rho stg (js + 1) by unfold idxEL; ring,
        τC_el n inpf T0 e rho stg (js + 1) he hrho hstg h1]
      unfold τEL tJS tSG tRH; linarith
    have hj : js + 1 = MSv n inpf := by omega
    have ej : (js + 1) * (1 + TbJS n inpf) = MSv n inpf * (1 + TbJS n inpf) := by rw [hj]
    rcases Nat.lt_or_ge (stg + 1) (LLv n inpf) with h2 | h2
    · rw [show idxEL n inpf e rho stg js + 1 = idxEL n inpf e rho (stg + 1) 0 by unfold idxEL; linarith,
        τC_el n inpf T0 e rho (stg + 1) 0 he hrho h2 (by omega)]
      unfold τEL tJS tSG tRH; linarith
    have hs : stg + 1 = LLv n inpf := by omega
    have es : (stg + 1) * (1 + TbSG n inpf) = LLv n inpf * (1 + TbSG n inpf) := by rw [hs]
    have es' : (stg + 1) * MSv n inpf = LLv n inpf * MSv n inpf := by rw [hs]
    rcases Nat.lt_or_ge (rho + 1) (RRv n inpf) with h3 | h3
    · rw [show idxEL n inpf e rho stg js + 1 = idxEL n inpf e (rho + 1) 0 0 by unfold idxEL; linarith,
        τC_el n inpf T0 e (rho + 1) 0 0 he h3 (by omega) (by omega)]
      unfold τEL tJS tSG tRH; linarith
    have hr : rho + 1 = RRv n inpf := by omega
    have er : (rho + 1) * (1 + TbRH n inpf) = RRv n inpf * (1 + TbRH n inpf) := by rw [hr]
    have er' : (rho + 1) * (LLv n inpf * MSv n inpf) = RRv n inpf * (LLv n inpf * MSv n inpf) := by rw [hr]
    rcases Nat.lt_or_ge (e + 1) 2 with h4 | h4
    · have e0 : e = 0 := by omega
      subst e0
      rw [show idxEL n inpf 0 rho stg js + 1 = idxEL n inpf 1 0 0 0 by unfold idxEL; linarith,
        τC_el n inpf T0 1 0 0 0 (by omega) (by omega) (by omega) (by omega)]
      unfold τEL tJS tSG tRH; linarith
    have e1 : e = 1 := by omega
    subst e1
    have hN : idxEL n inpf 1 rho stg js + 1 = NEL n inpf := by unfold idxEL NEL; linarith
    rw [hN, τC, if_neg (lt_irrefl _), Nat.sub_self]
    unfold τMN tMN; linarith
  · have hc' : ¬ c + 1 < NEL n inpf := by omega
    rw [τC, if_neg hc, τC, if_neg hc', show c + 1 - NEL n inpf = c - NEL n inpf + 1 by omega]
    unfold τMN; linarith

end TFIMPhaseDiagram.Classical.M11

end
end


