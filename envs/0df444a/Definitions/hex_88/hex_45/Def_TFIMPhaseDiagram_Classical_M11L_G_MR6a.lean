-- Prove2me | Definitions.hex_88.hex_45.Def_TFIMPhaseDiagram_Classical_M11L_G_MR6a
-- name    : TFIMPhaseDiagram_Classical_M11L_G_MR6a
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T11:09:52.445875+00:00
-- url     : https://prove2.me/theorems/8845e114-ec22-5bea-ad5d-642f3364b345
-- title:
--   Theorem 11 program verification, module G_MR6a
-- statement:
--   Library module `G_MR6a` of the machine-checked verification of the real-RAM program behind Theorem 11 (computational phase diagram of the transverse-field Ising model): the Proposition 15 cycle sampler, the main program, Hoare-style step-exact specifications of its blocks and loops, the law of the block-Glauber chain it runs, and the probabilistic accuracy analysis. The module consists of definitions and fully proved supporting lemmas; it states no open problems.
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

private lemma hlbL_MR6_1 (n : ℕ) : 3 ≤ QB0 n ∧ 4 ≤ T2 n ∧ 64 ≤ INB n ∧ 67 ≤ JB n ∧ 67 ≤ HBS n ∧ 67 ≤ EBS n ∧ 67 ≤ QB n ∧ 68 ≤ AE n ∧ 68 ≤ FLF n ∧ 68 ≤ FL0 n ∧ 68 ≤ ZF n ∧ 68 ≤ HM n ∧ 68 ≤ XB n := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
lemma spec_rha0 {n : ℕ} {inpf : ℕ → ℝ} {len : ℕ} (ω : Tape) (t : ℕ) (T0 : ℕ) (e : ℕ) :
    Spec prog ω t 1185 (RHI n inpf len ω T0 e (RRv n inpf)) 1 1186
      (BZI n inpf len ω T0 e 0) := by
  refine blk split_RHa0 str_RHa0 prelen_RHa0 (by simp only [List.length_append, len_RHa0]) _ _ _ ?_
  rintro R N ⟨⟨⟨⟨⟨⟨k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, copy, r10, r11, r49, r50, r51⟩, ⟨rowj, r25, r26, r27, ae, flf, zf, fl0⟩, ⟨a43, a29, a30, a12⟩, ⟨b27, b48, b28, b32, b44, b31⟩, ⟨c46, c45, c57⟩, ⟨d48, d49⟩, ⟨e47, e39, e52, e87, e58, e33⟩⟩, ⟨m41, m50, m51, m42, rowx⟩, hm⟩, r21, r22⟩, g53, g67, g84, g13, g23, g24⟩, g54, yi⟩
  try dsimp only at *
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  have hlb := hlbL_MR6_1 n
  simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_of_ne, Function.update_self] at k2 k3 k79 k80 k81 k82 k26 k69 k33 k63 k29 k28 k30 k31 k32 k35 k36 k37 k38 k39 k40 k70 k71 rowj a43 b27 b44 c46 c45 d48 d49 e47 e52 e87 m41 m50 m51 m42 rowx
  simp (config := {maxSteps := 4000000}) (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [b_RHa0, List.cons_append,
    List.nil_append, runList, stepI, Function.update_self, Function.update_of_ne, k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, r10, r11, r49, r50, r51, r25, r26, r27, a43, a29, a30, a12, b27, b48, b28, b32, b44, b31, c46, c45, c57, d48, d49, e47, e39, e52, e87, e58, e33, m41, m50, m51, m42, r21, r22, g53, g67, g84, g13, g54]
  refine ⟨⟨⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals try dsimp only
  all_goals try (simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_self, Function.update_of_ne, k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, r10, r11, r49, r50, r51, r25, r26, r27, a43, a29, a30, a12, b27, b48, b28, b32, b44, b31, c46, c45, c57, d48, d49, e47, e39, e52, e87, e58, e33, m41, m50, m51, m42, r21, r22, g53, g67, g84, g13, g54]; done)
  all_goals try (intro a ha; (try simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_of_ne]); first | exact copy a ha | exact rowj a ha | exact ae a ha | exact flf a ha | exact zf a ha | exact fl0 a ha)
  all_goals try (simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_self, Function.update_of_ne, k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, r10, r11, r49, r50, r51, r25, r26, r27, a43, a29, a30, a12, b27, b48, b28, b32, b44, b31, c46, c45, c57, d48, d49, e47, e39, e52, e87, e58, e33, m41, m50, m51, m42, r21, r22, g53, g67, g84, g13, g54, ceV] <;> (first | rfl | ring1 | omega))
  all_goals try (intro a ha; (try simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_of_ne]); first | exact rowx a ha | exact hm a ha | exact yi a ha)
  all_goals try (intro h; first | exact g23 (by omega) | exact g24 (by omega) | (exfalso; omega))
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

private lemma hlbL_MR6_2 (n : ℕ) : 3 ≤ QB0 n ∧ 4 ≤ T2 n ∧ 64 ≤ INB n ∧ 67 ≤ JB n ∧ 67 ≤ HBS n ∧ 67 ≤ EBS n ∧ 67 ≤ QB n ∧ 68 ≤ AE n ∧ 68 ≤ FLF n ∧ 68 ≤ FL0 n ∧ 68 ≤ ZF n ∧ 68 ≤ HM n ∧ 68 ≤ XB n := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
lemma spec_bzb0 {n : ℕ} {inpf : ℕ → ℝ} {len : ℕ} (ω : Tape) (t : ℕ) (T0 : ℕ) (e b : ℕ) (he : e < 2) :
    Spec prog ω t 1188 (BZI n inpf len ω T0 e b) 4 1192
      (BZI n inpf len ω T0 e (b + 1)) := by
  refine blk split_BZb0 str_BZb0 prelen_BZb0 (by simp only [List.length_append, len_BZb0]) _ _ _ ?_
  rintro R N ⟨⟨⟨⟨⟨⟨k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, copy, r10, r11, r49, r50, r51⟩, ⟨rowj, r25, r26, r27, ae, flf, zf, fl0⟩, ⟨a43, a29, a30, a12⟩, ⟨b27, b48, b28, b32, b44, b31⟩, ⟨c46, c45, c57⟩, ⟨d48, d49⟩, ⟨e47, e39, e52, e87, e58, e33⟩⟩, ⟨m41, m50, m51, m42, rowx⟩, hm⟩, r21, r22⟩, g53, g67, g84, g13, g23, g24⟩, yi, g85, cz⟩
  try dsimp only at *
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  have hlb := hlbL_MR6_2 n
  simp (disch := first | (clear * - hlb; omega) | (clear * - hlb he; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 he; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 he ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 he hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 he hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 he hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 he ha hk this; omega) | omega) only [Function.update_of_ne, Function.update_self] at k2 k3 k79 k80 k81 k82 k26 k69 k33 k63 k29 k28 k30 k31 k32 k35 k36 k37 k38 k39 k40 k70 k71 rowj a43 b27 b44 c46 c45 d48 d49 e47 e52 e87 m41 m50 m51 m42 rowx
  have he' : e * RRv n inpf ≤ RRv n inpf := by
    calc e * RRv n inpf ≤ 1 * RRv n inpf := Nat.mul_le_mul_right _ (by omega)
      _ = RRv n inpf := one_mul _
  simp (config := {maxSteps := 4000000}) (disch := first | (clear * - hlb; omega) | (clear * - hlb he; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 he; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 he ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 he hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 he hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 he hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 he ha hk this; omega) | omega) only [b_BZb0, List.cons_append,
    List.nil_append, runList, stepI, Function.update_self, Function.update_of_ne, k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, r10, r11, r49, r50, r51, r25, r26, r27, a43, a29, a30, a12, b27, b48, b28, b32, b44, b31, c46, c45, c57, d48, d49, e47, e39, e52, e87, e58, e33, m41, m50, m51, m42, r21, r22, g53, g67, g84, g13, g85]
  refine ⟨⟨⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals try dsimp only
  all_goals try (simp (disch := first | (clear * - hlb; omega) | (clear * - hlb he; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 he; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 he ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 he hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 he hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 he hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 he ha hk this; omega) | omega) only [Function.update_self, Function.update_of_ne, k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, r10, r11, r49, r50, r51, r25, r26, r27, a43, a29, a30, a12, b27, b48, b28, b32, b44, b31, c46, c45, c57, d48, d49, e47, e39, e52, e87, e58, e33, m41, m50, m51, m42, r21, r22, g53, g67, g84, g13, g85]; done)
  all_goals try (intro a ha; (try simp (disch := first | (clear * - hlb; omega) | (clear * - hlb he; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 he; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 he ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 he hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 he hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 he hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 he ha hk this; omega) | omega) only [Function.update_of_ne]); first | exact copy a ha | exact rowj a ha | exact ae a ha | exact flf a ha | exact zf a ha | exact fl0 a ha)
  all_goals try (simp (disch := first | (clear * - hlb; omega) | (clear * - hlb he; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 he; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 he ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 he hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 he hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 he hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 he ha hk this; omega) | omega) only [Function.update_self, Function.update_of_ne, k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, r10, r11, r49, r50, r51, r25, r26, r27, a43, a29, a30, a12, b27, b48, b28, b32, b44, b31, c46, c45, c57, d48, d49, e47, e39, e52, e87, e58, e33, m41, m50, m51, m42, r21, r22, g53, g67, g84, g13, g85, ceV] <;> (first | rfl | ring1 | omega))
  all_goals try (intro a ha; (try simp (disch := first | (clear * - hlb; omega) | (clear * - hlb he; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 he; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 he ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 he hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 he hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 he hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 he ha hk this; omega) | omega) only [Function.update_of_ne]); first | exact rowx a ha | exact hm a ha | exact yi a ha)
  all_goals try (intro h; first | exact g23 (by omega) | exact g24 (by omega) | (exfalso; omega))
  all_goals intro a ha
  all_goals rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha | ha
  · simp (disch := first | (clear * - hlb; omega) | (clear * - hlb he; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 he; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 he ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 he hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 he hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 he hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 he ha hk this; omega) | omega) only [Function.update_of_ne]; exact cz a ha
  · subst ha; simp (disch := first | (clear * - hlb; omega) | (clear * - hlb he; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 he; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 he ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 he hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 he hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 he hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 he ha hk this; omega) | omega) only [Function.update_self, Function.update_of_ne]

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

private lemma hlbL_MR6_3 (n : ℕ) : 3 ≤ QB0 n ∧ 4 ≤ T2 n ∧ 64 ≤ INB n ∧ 67 ≤ JB n ∧ 67 ≤ HBS n ∧ 67 ≤ EBS n ∧ 67 ≤ QB n ∧ 68 ≤ AE n ∧ 68 ≤ FLF n ∧ 68 ≤ FL0 n ∧ 68 ≤ ZF n ∧ 68 ≤ HM n ∧ 68 ≤ XB n := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
lemma spec_bza0 {n : ℕ} {inpf : ℕ → ℝ} {len : ℕ} (ω : Tape) (t : ℕ) (T0 : ℕ) (e : ℕ) :
    Spec prog ω t 1193 (BZI n inpf len ω T0 e (NBKv n inpf + 1)) 1 1194
      (BCI n inpf len ω T0 e 0) := by
  refine blk split_BZa0 str_BZa0 prelen_BZa0 (by simp only [List.length_append, len_BZa0]) _ _ _ ?_
  rintro R N ⟨⟨⟨⟨⟨⟨k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, copy, r10, r11, r49, r50, r51⟩, ⟨rowj, r25, r26, r27, ae, flf, zf, fl0⟩, ⟨a43, a29, a30, a12⟩, ⟨b27, b48, b28, b32, b44, b31⟩, ⟨c46, c45, c57⟩, ⟨d48, d49⟩, ⟨e47, e39, e52, e87, e58, e33⟩⟩, ⟨m41, m50, m51, m42, rowx⟩, hm⟩, r21, r22⟩, g53, g67, g84, g13, g23, g24⟩, yi, g85, cz⟩
  try dsimp only at *
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  have hlb := hlbL_MR6_3 n
  simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_of_ne, Function.update_self] at k2 k3 k79 k80 k81 k82 k26 k69 k33 k63 k29 k28 k30 k31 k32 k35 k36 k37 k38 k39 k40 k70 k71 rowj a43 b27 b44 c46 c45 d48 d49 e47 e52 e87 m41 m50 m51 m42 rowx
  simp (config := {maxSteps := 4000000}) (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [b_BZa0, List.cons_append,
    List.nil_append, runList, stepI, Function.update_self, Function.update_of_ne, k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, r10, r11, r49, r50, r51, r25, r26, r27, a43, a29, a30, a12, b27, b48, b28, b32, b44, b31, c46, c45, c57, d48, d49, e47, e39, e52, e87, e58, e33, m41, m50, m51, m42, r21, r22, g53, g67, g84, g13, g85]
  refine ⟨⟨⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals try dsimp only
  all_goals try (simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_self, Function.update_of_ne, k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, r10, r11, r49, r50, r51, r25, r26, r27, a43, a29, a30, a12, b27, b48, b28, b32, b44, b31, c46, c45, c57, d48, d49, e47, e39, e52, e87, e58, e33, m41, m50, m51, m42, r21, r22, g53, g67, g84, g13, g85]; done)
  all_goals try (intro a ha; (try simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_of_ne]); first | exact copy a ha | exact rowj a ha | exact ae a ha | exact flf a ha | exact zf a ha | exact fl0 a ha)
  all_goals try (simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_self, Function.update_of_ne, k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, r10, r11, r49, r50, r51, r25, r26, r27, a43, a29, a30, a12, b27, b48, b28, b32, b44, b31, c46, c45, c57, d48, d49, e47, e39, e52, e87, e58, e33, m41, m50, m51, m42, r21, r22, g53, g67, g84, g13, g85, ceV] <;> (first | rfl | ring1 | omega))
  all_goals try (intro a ha; (try simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_of_ne]); first | exact rowx a ha | exact hm a ha | exact yi a ha)
  all_goals try (intro h; first | exact g23 (by omega) | exact g24 (by omega) | (exfalso; omega))
  all_goals intro a ha
  all_goals rw [cz a ha]; simp [cntP]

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

private lemma hlbL_MR6_5 (n : ℕ) : 3 ≤ QB0 n ∧ 4 ≤ T2 n ∧ 64 ≤ INB n ∧ 67 ≤ JB n ∧ 67 ≤ HBS n ∧ 67 ≤ EBS n ∧ 67 ≤ QB n ∧ 68 ≤ AE n ∧ 68 ≤ FLF n ∧ 68 ≤ FL0 n ∧ 68 ≤ ZF n ∧ 68 ≤ HM n ∧ 68 ≤ XB n := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
lemma spec_bca0 {n : ℕ} {inpf : ℕ → ℝ} {len : ℕ} (ω : Tape) (t : ℕ) (T0 : ℕ) (e : ℕ) :
    Spec prog ω t 1231 (BCI n inpf len ω T0 e (RRv n inpf)) 6 1237
      (SCI n inpf len ω T0 e 0) := by
  refine blk split_BCa0 str_BCa0 prelen_BCa0 (by simp only [List.length_append, len_BCa0]) _ _ _ ?_
  rintro R N ⟨⟨⟨⟨⟨⟨k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, copy, r10, r11, r49, r50, r51⟩, ⟨rowj, r25, r26, r27, ae, flf, zf, fl0⟩, ⟨a43, a29, a30, a12⟩, ⟨b27, b48, b28, b32, b44, b31⟩, ⟨c46, c45, c57⟩, ⟨d48, d49⟩, ⟨e47, e39, e52, e87, e58, e33⟩⟩, ⟨m41, m50, m51, m42, rowx⟩, hm⟩, r21, r22⟩, g53, g67, g84, g13, g23, g24⟩, yi, g54, cn⟩
  try dsimp only at *
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  have hlb := hlbL_MR6_5 n
  simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_of_ne, Function.update_self] at k2 k3 k79 k80 k81 k82 k26 k69 k33 k63 k29 k28 k30 k31 k32 k35 k36 k37 k38 k39 k40 k70 k71 rowj a43 b27 b44 c46 c45 d48 d49 e47 e52 e87 m41 m50 m51 m42 rowx
  simp (config := {maxSteps := 4000000}) (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [b_BCa0, List.cons_append,
    List.nil_append, runList, stepI, Function.update_self, Function.update_of_ne, k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, r10, r11, r49, r50, r51, r25, r26, r27, a43, a29, a30, a12, b27, b48, b28, b32, b44, b31, c46, c45, c57, d48, d49, e47, e39, e52, e87, e58, e33, m41, m50, m51, m42, r21, r22, g53, g67, g84, g13, g54]
  refine ⟨⟨⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  all_goals try dsimp only
  all_goals try (simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_self, Function.update_of_ne, k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, r10, r11, r49, r50, r51, r25, r26, r27, a43, a29, a30, a12, b27, b48, b28, b32, b44, b31, c46, c45, c57, d48, d49, e47, e39, e52, e87, e58, e33, m41, m50, m51, m42, r21, r22, g53, g67, g84, g13, g54]; done)
  all_goals try (intro a ha; (try simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_of_ne]); first | exact copy a ha | exact rowj a ha | exact ae a ha | exact flf a ha | exact zf a ha | exact fl0 a ha)
  all_goals try (simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_self, Function.update_of_ne, k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, r10, r11, r49, r50, r51, r25, r26, r27, a43, a29, a30, a12, b27, b48, b28, b32, b44, b31, c46, c45, c57, d48, d49, e47, e39, e52, e87, e58, e33, m41, m50, m51, m42, r21, r22, g53, g67, g84, g13, g54, accP, ansP, Finset.sum_range_zero] <;> (first | rfl | ring1 | omega))
  all_goals try (intro a ha; (try simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_of_ne]); first | exact rowx a ha | exact hm a ha | exact yi a ha)
  all_goals try (intro h; first | exact g23 (by omega) | exact g24 (by omega) | (exfalso; omega))
  all_goals intro a ha
  all_goals simp (disch := first | (clear * - hlb; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha hk this; omega) | omega) only [Function.update_of_ne]; exact cn a ha

end TFIMPhaseDiagram.Classical.M11

end
end


