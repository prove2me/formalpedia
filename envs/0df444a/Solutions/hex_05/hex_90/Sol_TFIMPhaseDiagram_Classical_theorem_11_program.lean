-- Prove2me | solution 1 for TFIMPhaseDiagram.Classical.theorem_11_program
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:04:49.317166+00:00
-- url     : https://prove2.me/submissions/a3e9cb6c-1f46-42f2-9194-f402980904a0

import Definitions.hex_91.hex_4d.Def_TFIMPhaseDiagram_Classical_M11L_G_CHMR
import Definitions.hex_90.hex_7c.Def_TFIMPhaseDiagram_Classical_M11L_G_MR3
import Definitions.hex_47.hex_f7.Def_TFIMPhaseDiagram_Classical_M11L_MR6_4
import Definitions.hex_48.hex_09.Def_TFIMPhaseDiagram_Classical_M11L_MR6_6
import Definitions.hex_a0.hex_61.Def_TFIMPhaseDiagram_Classical_M11L_G_MR6b
import Definitions.hex_cb.hex_3c.Def_TFIMPhaseDiagram_Classical_M11L_MRadm
import Definitions.hex_da.hex_77.Def_TFIMPhaseDiagram_Classical_M11L_G_PLPF
import Definitions.hex_dd.hex_3e.Def_TFIMPhaseDiagram_Classical_M11L_MBND
import Definitions.hex_ff.hex_cc.Def_TFIMPhaseDiagram_Classical_M11L_G_TB
section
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
end
section
section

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

private lemma hlbL_MR4 (n : ℕ) : 3 ≤ QB0 n ∧ 4 ≤ T2 n ∧ 64 ≤ INB n ∧ 67 ≤ JB n ∧ 67 ≤ HBS n ∧ 67 ≤ EBS n ∧ 67 ≤ QB n ∧ 68 ≤ AE n ∧ 68 ≤ FLF n ∧ 68 ≤ FL0 n ∧ 68 ≤ ZF n ∧ 68 ≤ HM n ∧ 68 ≤ XB n := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

lemma gb_basic {n : ℕ} {inpf : ℕ → ℝ} {len : ℕ} {x : Regs} (h : Gb n inpf len x) :
    x.2 2 = 1 ∧ x.2 3 = 0 ∧ x.2 79 = 2 ∧ x.2 26 = n ∧ x.2 43 = LLv n inpf ∧ x.2 44 = MSv n inpf ∧
      x.2 45 = RRv n inpf ∧ x.2 47 = NAv n inpf ∧ x.2 52 = NBKv n inpf ∧ x.2 87 = NBKv n inpf + 1 ∧
      x.2 36 = FLF n ∧ x.2 50 = XB n + n * Mv n inpf + Mv n inpf ∧
      x.2 51 = XB n + n * Mv n inpf + Mv n inpf + RRv n inpf + RRv n inpf := by
  obtain ⟨⟨⟨C, A, ⟨a43, -⟩, ⟨-, -, -, -, b44, -⟩, ⟨-, c45, -⟩, -, ⟨e47, -, e52, e87, -⟩⟩, L, -⟩, -⟩ := h
  have k2 := C.n2; have k3 := C.n3; have k79 := C.n79; have k26 := C.n26; have k36 := C.n36
  have m50 := L.n50; have m51 := L.n51
  dsimp only at *
  simp (disch := omega) only [Function.update_of_ne] at k2 k3 k79 k26 k36 a43 b44 c45 e47 e52 e87 m50 m51
  exact ⟨k2, k3, k79, k26, a43, b44, c45, e47, e52, e87, k36, m50, m51⟩

lemma lay_ge (n : ℕ) : 64 ≤ INB n ∧ INB n + T2 n ≤ JB n + n * n + n + n + 1 + n ∧ FL0 n = FLF n + n ∧
    XB n = FLF n + n + n + n + n ∧ 64 ≤ FLF n := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  have hlb := hlbL_MR4 n
  omega

set_option maxHeartbeats 4000000 in
lemma jsi_fr {n : ℕ} {inpf : ℕ → ℝ} {len : ℕ} {ω : Tape} {T0 e rho stg js : ℕ} (he : e < 2)
    (hrho : rho ≤ RRv n inpf) (x0 x : Regs)
    (h : JSI n inpf len ω T0 e rho stg js x0) (hfr : FrCh n inpf x0 x) (p2 : x.2 2 = 1) (p3 : x.2 3 = 0) :
    JSI n inpf len ω T0 e rho stg js x := by
  obtain ⟨⟨⟨⟨hgb, g53, g67, g84, g13, g23, g24⟩, g54, yi⟩, g55, g17⟩, g14, g56, g16⟩ := h
  have hgb' := gb_fr x0 x hgb hfr p2 p3
  have hm : e * RRv n inpf ≤ 1 * RRv n inpf := Nat.mul_le_mul_right _ (by omega)
  refine ⟨⟨⟨⟨hgb', ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact (frN hfr 53 (by norm_num) (by norm_num)).trans g53
  · exact (frN hfr 67 (by norm_num) (by norm_num)).trans g67
  · exact (frN hfr 84 (by norm_num) (by norm_num)).trans g84
  · exact (frR_c hfr 13 (by norm_num)).trans g13
  · intro h; exact (frR_c hfr 23 (by norm_num)).trans (g23 h)
  · intro h; exact (frR_c hfr 24 (by norm_num)).trans (g24 h)
  · exact (frN hfr 54 (by norm_num) (by norm_num)).trans g54
  · intro a ha; exact (frR_mid hfr _ (by omega) (by omega)).trans (yi a ha)
  · exact (frN hfr 55 (by norm_num) (by norm_num)).trans g55
  · exact (frR_c hfr 17 (by norm_num)).trans g17
  · exact (frR_c hfr 14 (by norm_num)).trans g14
  · exact (frN hfr 56 (by norm_num) (by norm_num)).trans g56
  · exact (frR_c hfr 16 (by norm_num)).trans g16

lemma cfC_el {n : ℕ} {inpf : ℕ → ℝ} (e rho stg js : ℕ) (he : e < 2) (hrho : rho < RRv n inpf)
    (hstg : stg < LLv n inpf) (hjs : js < MSv n inpf) (R : ℕ → ℝ)
    (hflf : ∀ k < n, R (FLF n + k) = flv n inpf k) (hfl0 : ∀ k < n, R (FL0 n + k) = 0) :
    ∀ i < n, cfC n inpf (idxEL n inpf e rho stg js) i = R (FLF n + e * n + i) := by
  obtain ⟨i1, i2, -, -, -⟩ := idx_facts n inpf e rho stg js he hrho hstg hjs
  intro i hi
  unfold cfC; rw [if_pos i1, i2]
  have h0 := (lay_ge n).2.2.1
  interval_cases e
  · simp only [if_pos rfl, zero_mul, add_zero]; exact (hflf i hi).symm
  · simp only [one_ne_zero, if_false, one_mul]; rw [← h0]; exact (hfl0 i hi).symm

lemma WcF_el {n : ℕ} {inpf : ℕ → ℝ} (hn : 0 < n) (ω : Tape) (T0 e rho stg js : ℕ) (he : e < 2)
    (hrho : rho < RRv n inpf) (hstg : stg < LLv n inpf) (hjs : js < MSv n inpf) (R : ℕ → ℝ)
    (hflf : ∀ k < n, R (FLF n + k) = flv n inpf k) (hfl0 : ∀ k < n, R (FL0 n + k) = 0) :
    Wv n inpf (chFin n inpf (fun i => R (FLF n + e * n + i)) ((stg : ℝ) * ceV n inpf e * (1 / Lr n inpf)) ω
        (τEL n inpf T0 e rho stg js)) = WcF n inpf ω T0 (idxEL n inpf e rho stg js) := by
  obtain ⟨i1, i2, i3, i4, i5⟩ := idx_facts n inpf e rho stg js he hrho hstg hjs
  unfold WcF τC scC
  rw [if_pos i1, if_pos i1, i2, i3, i4, i5,
    chFin_congr hn inpf _ _ (fun i hi => (cfC_el e rho stg js he hrho hstg hjs R hflf hfl0 i hi).symm)]

lemma spec_jscall {n : ℕ} {inpf : ℕ → ℝ} {len : ℕ} (hn : 0 < n)
    (hfl : ∀ i < n, flv n inpf i = 0 ∨ flv n inpf i = 1)
    (ω : Tape) (T0 e rho stg js : ℕ) (he : e < 2) (hrho : rho < RRv n inpf) (hstg : stg < LLv n inpf)
    (hjs : js < MSv n inpf) :
    Spec prog ω (τEL n inpf T0 e rho stg js) 1353 (fun x => JSI n inpf len ω T0 e rho stg js x ∧ x.2 68 = 0)
      (Tch n inpf) 1151
      (fun x => JSI n inpf len ω T0 e rho stg js x ∧ x.1 18 = WcF n inpf ω T0 (idxEL n inpf e rho stg js)) := by
  rintro R N ⟨hj, h68⟩
  have hm2 : HM2 n inpf len (R, Function.update N 63 (T2 n)) := hj.1.1.1.1.1
  have hA := hm2.1.2.1
  obtain ⟨g0, g1, g2, g3, g4⟩ := lay_ge n
  have hpre : ChainPre n inpf len (FLF n + e * n) ((stg : ℝ) * ceV n inpf e * (1 / Lr n inpf)) 0 (R, N) := by
    refine ⟨hm2, hj.1.1.1.2.2.1, hj.2.1, h68, Or.inl rfl, by omega, ?_, ?_⟩
    · interval_cases e <;> omega
    · intro i hi
      interval_cases e
      · simp only [zero_mul, add_zero]; rw [show R (FLF n + i) = flv n inpf i from hA.flf i hi]; exact hfl i hi
      · left; rw [one_mul, ← g2]; exact hA.fl0 i hi
  obtain ⟨R', N', hex, hfr, p2, p3, h18, -⟩ := spec_chain hn ω (τEL n inpf T0 e rho stg js) _ _ 0 (R, N) hpre R N rfl
  refine ⟨R', N', by simpa using hex, jsi_fr he hrho.le _ _ hj hfr p2 p3, ?_⟩
  dsimp only at h18 ⊢
  rw [h18]
  exact WcF_el hn ω T0 e rho stg js he hrho hstg hjs R (fun k hk => hA.flf k hk) (fun k hk => hA.fl0 k hk)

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

section Loops
variable {n : ℕ} {inpf : ℕ → ℝ} {len : ℕ} (hn : 0 < n) (hfl : ∀ i < n, flv n inpf i = 0 ∨ flv n inpf i = 1)
include hn hfl

lemma spec_jsbody (ω : Tape) (T0 e rho stg js : ℕ) (he : e < 2) (hrho : rho < RRv n inpf)
    (hstg : stg < LLv n inpf) (hjs : js < MSv n inpf) :
    Spec prog ω (tJS n inpf T0 e rho stg + js * (1 + TbJS n inpf) + 1) 1149 (JSI n inpf len ω T0 e rho stg js)
      (TbJS n inpf) 1147 (JSI n inpf len ω T0 e rho stg (js + 1)) := by
  set t := tJS n inpf T0 e rho stg + js * (1 + TbJS n inpf) + 1
  have h1 := spec_jsb0 (n := n) (inpf := inpf) (len := len) ω t T0 e rho stg js
  have h2 : Spec prog ω (t + 1) 1150 (fun x => JSI n inpf len ω T0 e rho stg js x ∧ x.2 68 = 0) 1 1353
      (fun x => JSI n inpf len ω T0 e rho stg js x ∧ x.2 68 = 0) :=
    Spec.jmp _ 1150 1353 get_JSb1 _ (fun x hx => by
      obtain ⟨b2, b3, -⟩ := gb_basic hx.1.1.1.1.1; exact ⟨b3, b2⟩)
  have h3 : Spec prog ω (t + 1 + 1) 1353 (fun x => JSI n inpf len ω T0 e rho stg js x ∧ x.2 68 = 0) (Tch n inpf) 1151
      (fun x => JSI n inpf len ω T0 e rho stg js x ∧ x.1 18 = WcF n inpf ω T0 (idxEL n inpf e rho stg js)) :=
    (spec_jscall hn hfl ω T0 e rho stg js he hrho hstg hjs).cast (by simp only [t, τEL]) rfl
  have h4 := spec_cret0 (n := n) (inpf := inpf) (len := len) ω (t + 1 + 1 + Tch n inpf) T0 e rho stg js
  have h5 : Spec prog ω (t + 1 + 1 + Tch n inpf + 15) 1166 (JSI n inpf len ω T0 e rho stg (js + 1)) 1 1147
      (JSI n inpf len ω T0 e rho stg (js + 1)) :=
    Spec.jmp _ 1166 1147 get_cret01 _ (fun x hx => by
      obtain ⟨b2, b3, -⟩ := gb_basic hx.1.1.1.1; exact ⟨b3, b2⟩)
  exact (h1.seq (h2.seq (h3.seq (h4.seq h5)))).cast rfl (by unfold TbJS; ring)

lemma spec_jsloop (ω : Tape) (T0 e rho stg : ℕ) (he : e < 2) (hrho : rho < RRv n inpf)
    (hstg : stg < LLv n inpf) :
    Spec prog ω (tJS n inpf T0 e rho stg) 1147 (JSI n inpf len ω T0 e rho stg 0)
      (TJS n inpf) 1167 (JSI n inpf len ω T0 e rho stg (MSv n inpf)) := by
  have hinv : ∀ i ≤ MSv n inpf, ∀ x, JSI n inpf len ω T0 e rho stg i x →
      x.2 56 = i ∧ x.2 44 = MSv n inpf ∧ x.2 3 = 0 ∧ x.2 2 = 1 := fun i _ x hx => by
    obtain ⟨b2, b3, -, -, -, b44, -⟩ := gb_basic hx.1.1.1.1; exact ⟨hx.2.2.1, b44, b3, b2⟩
  have hbody : ∀ i < MSv n inpf, Spec prog ω (tau (tJS n inpf T0 e rho stg) (fun _ => TbJS n inpf) i + 1) 1149
      (JSI n inpf len ω T0 e rho stg i) (TbJS n inpf) 1147 (JSI n inpf len ω T0 e rho stg (i + 1)) :=
    fun i hi => (spec_jsbody hn hfl ω T0 e rho stg i he hrho hstg hi).cast (by rw [tau_const]) rfl
  have := loop_gen (P := prog) (ω := ω) 1147 1167 56 44 1149 get_JSh0 get_JSh1 (MSv n inpf) (tJS n inpf T0 e rho stg)
    (fun _ => TbJS n inpf) (JSI n inpf len ω T0 e rho stg) hinv hbody
  rw [loopTime_const] at this
  exact this.cast rfl (by unfold TJS; ring)

lemma spec_sgbody (ω : Tape) (T0 e rho stg : ℕ) (he : e < 2) (hrho : rho < RRv n inpf)
    (hstg : stg < LLv n inpf) :
    Spec prog ω (tSG n inpf T0 e rho + stg * (1 + TbSG n inpf) + 1) 1134 (SGI n inpf len ω T0 e rho stg)
      (TbSG n inpf) 1132 (SGI n inpf len ω T0 e rho (stg + 1)) := by
  set t := tSG n inpf T0 e rho + stg * (1 + TbSG n inpf) + 1
  have h1 := spec_sgb0 (n := n) (inpf := inpf) (len := len) ω t T0 e rho stg
  have h2 : Spec prog ω (t + 13) 1147 (JSI n inpf len ω T0 e rho stg 0) (TJS n inpf) 1167
      (JSI n inpf len ω T0 e rho stg (MSv n inpf)) :=
    (spec_jsloop hn hfl ω T0 e rho stg he hrho hstg).cast (by simp only [t, tJS]) rfl
  have h3 := spec_jsa0 (n := n) (inpf := inpf) (len := len) ω (t + 13 + TJS n inpf) T0 e rho stg
  have h4 : Spec prog ω (t + 13 + TJS n inpf + 11) 1178 (SGI n inpf len ω T0 e rho (stg + 1)) 1 1132
      (SGI n inpf len ω T0 e rho (stg + 1)) :=
    Spec.jmp _ 1178 1132 get_JSa1 _ (fun x hx => by
      obtain ⟨b2, b3, -⟩ := gb_basic hx.1.1.1; exact ⟨b3, b2⟩)
  exact (h1.seq (h2.seq (h3.seq h4))).cast rfl (by unfold TbSG; ring)

lemma spec_sgloop (ω : Tape) (T0 e rho : ℕ) (he : e < 2) (hrho : rho < RRv n inpf) :
    Spec prog ω (tSG n inpf T0 e rho) 1132 (SGI n inpf len ω T0 e rho 0)
      (TSG n inpf) 1179 (SGI n inpf len ω T0 e rho (LLv n inpf)) := by
  have hinv : ∀ i ≤ LLv n inpf, ∀ x, SGI n inpf len ω T0 e rho i x →
      x.2 55 = i ∧ x.2 43 = LLv n inpf ∧ x.2 3 = 0 ∧ x.2 2 = 1 := fun i _ x hx => by
    obtain ⟨b2, b3, -, -, b43, -⟩ := gb_basic hx.1.1.1; exact ⟨hx.2.1, b43, b3, b2⟩
  have hbody : ∀ i < LLv n inpf, Spec prog ω (tau (tSG n inpf T0 e rho) (fun _ => TbSG n inpf) i + 1) 1134
      (SGI n inpf len ω T0 e rho i) (TbSG n inpf) 1132 (SGI n inpf len ω T0 e rho (i + 1)) :=
    fun i hi => (spec_sgbody hn hfl ω T0 e rho i he hrho hi).cast (by rw [tau_const]) rfl
  have := loop_gen (P := prog) (ω := ω) 1132 1179 55 43 1134 get_SGh0 get_SGh1 (LLv n inpf) (tSG n inpf T0 e rho)
    (fun _ => TbSG n inpf) (SGI n inpf len ω T0 e rho) hinv hbody
  rw [loopTime_const] at this
  exact this.cast rfl (by unfold TSG; ring)

lemma spec_rhbody (ω : Tape) (T0 e rho : ℕ) (he : e < 2) (hrho : rho < RRv n inpf) :
    Spec prog ω (tRH n inpf T0 e + rho * (1 + TbRH n inpf) + 1) 1128 (RHI n inpf len ω T0 e rho)
      (TbRH n inpf) 1126 (RHI n inpf len ω T0 e (rho + 1)) := by
  set t := tRH n inpf T0 e + rho * (1 + TbRH n inpf) + 1
  have h1 := spec_rhb0 (n := n) (inpf := inpf) (len := len) ω t T0 e rho
  have h2 : Spec prog ω (t + 4) 1132 (SGI n inpf len ω T0 e rho 0) (TSG n inpf) 1179
      (SGI n inpf len ω T0 e rho (LLv n inpf)) :=
    (spec_sgloop hn hfl ω T0 e rho he hrho).cast (by simp only [t, tSG]) rfl
  have h3 := spec_sga0 (n := n) (inpf := inpf) (len := len) ω (t + 4 + TSG n inpf) T0 e rho
  have h4 : Spec prog ω (t + 4 + TSG n inpf + 5) 1184 (RHI n inpf len ω T0 e (rho + 1)) 1 1126
      (RHI n inpf len ω T0 e (rho + 1)) :=
    Spec.jmp _ 1184 1126 get_SGa1 _ (fun x hx => by
      obtain ⟨b2, b3, -⟩ := gb_basic hx.1.1; exact ⟨b3, b2⟩)
  exact (h1.seq (h2.seq (h3.seq h4))).cast rfl (by unfold TbRH; ring)

lemma spec_rhloop (ω : Tape) (T0 e : ℕ) (he : e < 2) :
    Spec prog ω (tRH n inpf T0 e) 1126 (RHI n inpf len ω T0 e 0)
      (TRH n inpf) 1185 (RHI n inpf len ω T0 e (RRv n inpf)) := by
  have hinv : ∀ i ≤ RRv n inpf, ∀ x, RHI n inpf len ω T0 e i x →
      x.2 54 = i ∧ x.2 45 = RRv n inpf ∧ x.2 3 = 0 ∧ x.2 2 = 1 := fun i _ x hx => by
    obtain ⟨b2, b3, -, -, -, -, b45, -⟩ := gb_basic hx.1.1; exact ⟨hx.2.1, b45, b3, b2⟩
  have hbody : ∀ i < RRv n inpf, Spec prog ω (tau (tRH n inpf T0 e) (fun _ => TbRH n inpf) i + 1) 1128
      (RHI n inpf len ω T0 e i) (TbRH n inpf) 1126 (RHI n inpf len ω T0 e (i + 1)) :=
    fun i hi => (spec_rhbody hn hfl ω T0 e i he hi).cast (by rw [tau_const]) rfl
  have := loop_gen (P := prog) (ω := ω) 1126 1185 54 45 1128 get_RHh0 get_RHh1 (RRv n inpf) (tRH n inpf T0 e)
    (fun _ => TbRH n inpf) (RHI n inpf len ω T0 e) hinv hbody
  rw [loopTime_const] at this
  exact this.cast rfl (by unfold TRH; ring)

end Loops

end TFIMPhaseDiagram.Classical.M11

end
end
section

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

lemma mni_fr {n : ℕ} {inpf : ℕ → ℝ} {len : ℕ} {ω : Tape} {T0 a : ℕ} (x0 x : Regs)
    (h : MNI n inpf len ω T0 a x0) (hfr : FrCh n inpf x0 x) (p2 : x.2 2 = 1) (p3 : x.2 3 = 0) :
    MNI n inpf len ω T0 a x := by
  obtain ⟨hgb, g23, g24, g56, g20⟩ := h
  exact ⟨gb_fr x0 x hgb hfr p2 p3, (frR_c hfr 23 (by norm_num)).trans g23, (frR_c hfr 24 (by norm_num)).trans g24,
    (frN hfr 56 (by norm_num) (by norm_num)).trans g56, (frR_c hfr 20 (by norm_num)).trans g20⟩

lemma spec_mncall {n : ℕ} {inpf : ℕ → ℝ} {len : ℕ} (hn : 0 < n)
    (hfl : ∀ i < n, flv n inpf i = 0 ∨ flv n inpf i = 1) (ω : Tape) (T0 a : ℕ) :
    Spec prog ω (τMN n inpf T0 a) 1353
      (fun x => MNI n inpf len ω T0 a x ∧ x.2 67 = FLF n ∧ x.1 14 = lamv n inpf ∧ x.2 68 = 1)
      (Tch n inpf + 1) 1295
      (fun x => MNI n inpf len ω T0 a x ∧ x.1 18 = WcF n inpf ω T0 (NEL n inpf + a) ∧
        x.1 19 = ScF n inpf ω T0 (NEL n inpf + a)) := by
  rintro R N ⟨hj, h67, h14, h68⟩
  have hm2 : HM2 n inpf len (R, Function.update N 63 (T2 n)) := hj.1.1
  have hA := hm2.1.2.1
  obtain ⟨g0, g1, g2, g3, g4⟩ := lay_ge n
  have hpre : ChainPre n inpf len (FLF n) (lamv n inpf) 1 (R, N) := by
    refine ⟨hm2, h67, h14, h68, Or.inr rfl, by omega, by omega, ?_⟩
    intro i hi
    rw [show (R, N).1 (FLF n + i) = flv n inpf i from hA.flf i hi]; exact hfl i hi
  obtain ⟨R', N', hex, hfr, p2, p3, h18, h19⟩ := spec_chain hn ω (τMN n inpf T0 a) _ _ 1 (R, N) hpre R N rfl
  have hc : ∀ i < n, cfC n inpf (NEL n inpf + a) i = (fun i => (R, N).1 (FLF n + i)) i := by
    intro i hi; unfold cfC; rw [if_neg (by omega)]; exact (hA.flf i hi).symm
  have hτ : τC n inpf T0 (NEL n inpf + a) = τMN n inpf T0 a := by
    unfold τC; rw [if_neg (by omega), Nat.add_sub_cancel_left]
  have hs : scC n inpf (NEL n inpf + a) = lamv n inpf := by unfold scC; rw [if_neg (by omega)]
  refine ⟨R', N', by simpa using hex, mni_fr _ _ hj hfr p2 p3, ?_, ?_⟩
  · dsimp only at h18 ⊢; rw [h18]; unfold WcF; rw [hτ, hs, chFin_congr hn inpf _ _ hc]
  · dsimp only at h19 ⊢; rw [h19]; unfold ScF; rw [hτ, hs, chFin_congr hn inpf _ _ hc]

section Loops
variable {n : ℕ} {inpf : ℕ → ℝ} {len : ℕ} (hn : 0 < n) (hfl : ∀ i < n, flv n inpf i = 0 ∨ flv n inpf i = 1)
include hn hfl

lemma spec_bzloop (ω : Tape) (t T0 e : ℕ) (he : e < 2) :
    Spec prog ω t 1186 (BZI n inpf len ω T0 e 0) (TBZ n inpf) 1193 (BZI n inpf len ω T0 e (NBKv n inpf + 1)) := by
  have hinv : ∀ i ≤ NBKv n inpf + 1, ∀ x, BZI n inpf len ω T0 e i x →
      x.2 85 = i ∧ x.2 87 = NBKv n inpf + 1 ∧ x.2 3 = 0 ∧ x.2 2 = 1 := fun i _ x hx => by
    obtain ⟨b2, b3, -, -, -, -, -, -, -, b87, -⟩ := gb_basic hx.1.1; exact ⟨hx.2.2.1, b87, b3, b2⟩
  have hbody : ∀ i < NBKv n inpf + 1, Spec prog ω (tau t (fun _ => 5) i + 1) 1188
      (BZI n inpf len ω T0 e i) 5 1186 (BZI n inpf len ω T0 e (i + 1)) := fun i hi => by
    have hj : Spec prog ω (tau t (fun _ => 5) i + 1 + 4) 1192 (BZI n inpf len ω T0 e (i + 1)) 1 1186
        (BZI n inpf len ω T0 e (i + 1)) :=
      Spec.jmp _ 1192 1186 get_BZb1 _ (fun x hx => by obtain ⟨b2, b3, -⟩ := gb_basic hx.1.1; exact ⟨b3, b2⟩)
    exact Spec.seq' (spec_bzb0 (n := n) (inpf := inpf) (len := len) ω _ T0 e i he) hj (by norm_num)
  have := loop_gen (P := prog) (ω := ω) 1186 1193 85 87 1188 get_BZh0 get_BZh1 (NBKv n inpf + 1) t
    (fun _ => 5) (BZI n inpf len ω T0 e) hinv hbody
  rw [loopTime_const] at this
  exact this.cast rfl (by unfold TBZ; ring)

lemma spec_bcloop (ω : Tape) (t T0 e : ℕ) (he : e < 2) :
    Spec prog ω t 1194 (BCI n inpf len ω T0 e 0) (TBC n inpf) 1231 (BCI n inpf len ω T0 e (RRv n inpf)) := by
  have hinv : ∀ i ≤ RRv n inpf, ∀ x, BCI n inpf len ω T0 e i x →
      x.2 54 = i ∧ x.2 45 = RRv n inpf ∧ x.2 3 = 0 ∧ x.2 2 = 1 := fun i _ x hx => by
    obtain ⟨b2, b3, -, -, -, -, b45, -⟩ := gb_basic hx.1.1; exact ⟨hx.2.2.1, b45, b3, b2⟩
  have hbody : ∀ i < RRv n inpf, Spec prog ω (tau t (fun _ => 35) i + 1) 1196
      (BCI n inpf len ω T0 e i) 35 1194 (BCI n inpf len ω T0 e (i + 1)) := fun i hi => by
    have hj : Spec prog ω (tau t (fun _ => 35) i + 1 + 34) 1230 (BCI n inpf len ω T0 e (i + 1)) 1 1194
        (BCI n inpf len ω T0 e (i + 1)) :=
      Spec.jmp _ 1230 1194 get_BCb1 _ (fun x hx => by obtain ⟨b2, b3, -⟩ := gb_basic hx.1.1; exact ⟨b3, b2⟩)
    exact Spec.seq' (spec_bcb0 (n := n) (inpf := inpf) (len := len) ω _ T0 e i hi he) hj (by norm_num)
  have := loop_gen (P := prog) (ω := ω) 1194 1231 54 45 1196 get_BCh0 get_BCh1 (RRv n inpf) t
    (fun _ => 35) (BCI n inpf len ω T0 e) hinv hbody
  rw [loopTime_const] at this
  exact this.cast rfl (by unfold TBC; ring)

lemma spec_scloop (ω : Tape) (t T0 e : ℕ) :
    Spec prog ω t 1237 (SCI n inpf len ω T0 e 0) (TSC n inpf) 1263 (SCI n inpf len ω T0 e (NBKv n inpf)) := by
  have hinv : ∀ i ≤ NBKv n inpf, ∀ x, SCI n inpf len ω T0 e i x →
      x.2 85 = i ∧ x.2 52 = NBKv n inpf ∧ x.2 3 = 0 ∧ x.2 2 = 1 := fun i _ x hx => by
    obtain ⟨b2, b3, -, -, -, -, -, -, b52, -⟩ := gb_basic hx.1.1; exact ⟨hx.2.2.1, b52, b3, b2⟩
  have hbody : ∀ i < NBKv n inpf, Spec prog ω (tau t (fun _ => 24) i + 1) 1239
      (SCI n inpf len ω T0 e i) 24 1237 (SCI n inpf len ω T0 e (i + 1)) := fun i hi => by
    have hj : Spec prog ω (tau t (fun _ => 24) i + 1 + 23) 1262 (SCI n inpf len ω T0 e (i + 1)) 1 1237
        (SCI n inpf len ω T0 e (i + 1)) :=
      Spec.jmp _ 1262 1237 get_SCb1 _ (fun x hx => by obtain ⟨b2, b3, -⟩ := gb_basic hx.1.1; exact ⟨b3, b2⟩)
    exact Spec.seq' (spec_scb0 (n := n) (inpf := inpf) (len := len) ω _ T0 e i hi) hj (by norm_num)
  have := loop_gen (P := prog) (ω := ω) 1237 1263 85 52 1239 get_SCh0 get_SCh1 (NBKv n inpf) t
    (fun _ => 24) (SCI n inpf len ω T0 e) hinv hbody
  rw [loopTime_const] at this
  exact this.cast rfl (by unfold TSC; ring)

lemma spec_elpart (ω : Tape) (T0 e : ℕ) (he : e < 2) :
    Spec prog ω (T0 + e * (1 + TbEL n inpf) + 1) 1125 (ELI n inpf len ω T0 e)
      (1 + TRH n inpf + 1 + TBZ n inpf + 1 + TBC n inpf + 6 + TSC n inpf) 1263
      (SCI n inpf len ω T0 e (NBKv n inpf)) := by
  set t := T0 + e * (1 + TbEL n inpf) + 1
  have h1 := spec_elb0 (n := n) (inpf := inpf) (len := len) ω t T0 e
  have h2 : Spec prog ω (t + 1) 1126 (RHI n inpf len ω T0 e 0) (TRH n inpf) 1185 (RHI n inpf len ω T0 e (RRv n inpf)) :=
    (spec_rhloop hn hfl ω T0 e he).cast (by simp only [t, tRH]) rfl
  have h3 := spec_rha0 (n := n) (inpf := inpf) (len := len) ω (t + 1 + TRH n inpf) T0 e
  have h4 := spec_bzloop hn hfl (len := len) ω (t + 1 + TRH n inpf + 1) T0 e he
  have h5 := spec_bza0 (n := n) (inpf := inpf) (len := len) ω (t + 1 + TRH n inpf + 1 + TBZ n inpf) T0 e
  have h6 := spec_bcloop hn hfl (len := len) ω (t + 1 + TRH n inpf + 1 + TBZ n inpf + 1) T0 e he
  have h7 := spec_bca0 (n := n) (inpf := inpf) (len := len) ω (t + 1 + TRH n inpf + 1 + TBZ n inpf + 1 + TBC n inpf) T0 e
  have h8 := spec_scloop hn hfl (len := len) ω (t + 1 + TRH n inpf + 1 + TBZ n inpf + 1 + TBC n inpf + 6) T0 e
  exact (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq h8))))))).cast rfl (by ring)

lemma spec_elbody (ω : Tape) (T0 e : ℕ) (he : e < 2) :
    Spec prog ω (tau T0 (fun _ => TbEL n inpf) e + 1) 1125 (ELI n inpf len ω T0 e)
      (TbEL n inpf) 1123 (ELI n inpf len ω T0 (e + 1)) := by
  rw [tau_const]
  have h1 := spec_elpart hn hfl (len := len) ω T0 e he
  set t := T0 + e * (1 + TbEL n inpf) + 1 + (1 + TRH n inpf + 1 + TBZ n inpf + 1 + TBC n inpf + 6 + TSC n inpf)
  have h3 : Spec prog ω (t + 18) 1281 (ELI n inpf len ω T0 (e + 1)) 1 1123 (ELI n inpf len ω T0 (e + 1)) :=
    Spec.jmp _ 1281 1123 get_SCa1 _ (fun x hx => by obtain ⟨b2, b3, -⟩ := gb_basic hx.1; exact ⟨b3, b2⟩)
  have h2 : Spec prog ω t 1263 (SCI n inpf len ω T0 e (NBKv n inpf)) 18 1281 (ELI n inpf len ω T0 (e + 1)) := by
    rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
    · exact spec_sca0_0 (n := n) (inpf := inpf) (len := len) ω t T0
    · exact spec_sca0_1 (n := n) (inpf := inpf) (len := len) ω t T0
  exact (h1.seq (h2.seq h3)).cast rfl (by unfold TbEL; ring)

lemma spec_elloop (ω : Tape) (T0 : ℕ) :
    Spec prog ω T0 1123 (ELI n inpf len ω T0 0) (TEL n inpf) 1282 (ELI n inpf len ω T0 2) := by
  have hinv : ∀ i ≤ 2, ∀ x, ELI n inpf len ω T0 i x → x.2 53 = i ∧ x.2 79 = 2 ∧ x.2 3 = 0 ∧ x.2 2 = 1 :=
    fun i _ x hx => by obtain ⟨b2, b3, b79, -⟩ := gb_basic hx.1; exact ⟨hx.2.1, b79, b3, b2⟩
  have := loop_gen (P := prog) (ω := ω) 1123 1282 53 79 1125 get_ELh0 get_ELh1 2 T0
    (fun _ => TbEL n inpf) (ELI n inpf len ω T0) hinv (fun i hi => spec_elbody hn hfl ω T0 i hi)
  rw [loopTime_const] at this
  exact this.cast rfl (by unfold TEL; ring)

lemma spec_mnbody (ω : Tape) (T0 a : ℕ) :
    Spec prog ω (tau (tMN n inpf T0) (fun _ => TbMN n inpf) a + 1) 1288 (MNI n inpf len ω T0 a)
      (TbMN n inpf) 1286 (MNI n inpf len ω T0 (a + 1)) := by
  rw [tau_const]
  set t := tMN n inpf T0 + a * (1 + TbMN n inpf) + 1
  have h1 := spec_mnb0 (n := n) (inpf := inpf) (len := len) ω t T0 a
  have h2 : Spec prog ω (t + 6) 1294
      (fun x => MNI n inpf len ω T0 a x ∧ x.2 67 = FLF n ∧ x.1 14 = lamv n inpf ∧ x.2 68 = 1) 1 1353
      (fun x => MNI n inpf len ω T0 a x ∧ x.2 67 = FLF n ∧ x.1 14 = lamv n inpf ∧ x.2 68 = 1) :=
    Spec.jmp _ 1294 1353 get_MNb1 _ (fun x hx => by obtain ⟨b2, b3, -⟩ := gb_basic hx.1.1; exact ⟨b3, b2⟩)
  have h3 : Spec prog ω (t + 6 + 1) 1353
      (fun x => MNI n inpf len ω T0 a x ∧ x.2 67 = FLF n ∧ x.1 14 = lamv n inpf ∧ x.2 68 = 1)
      (Tch n inpf + 1) 1295
      (fun x => MNI n inpf len ω T0 a x ∧ x.1 18 = WcF n inpf ω T0 (NEL n inpf + a) ∧
        x.1 19 = ScF n inpf ω T0 (NEL n inpf + a)) :=
    (spec_mncall hn hfl ω T0 a).cast (by simp only [t, τMN]) rfl
  have h4 := spec_cret1 (n := n) (inpf := inpf) (len := len) ω (t + 6 + 1 + (Tch n inpf + 1)) T0 a
  have h5 : Spec prog ω (t + 6 + 1 + (Tch n inpf + 1) + 15) 1310 (MNI n inpf len ω T0 (a + 1)) 1 1286
      (MNI n inpf len ω T0 (a + 1)) :=
    Spec.jmp _ 1310 1286 get_cret11 _ (fun x hx => by obtain ⟨b2, b3, -⟩ := gb_basic hx.1; exact ⟨b3, b2⟩)
  exact (h1.seq (h2.seq (h3.seq (h4.seq h5)))).cast rfl (by unfold TbMN; ring)

lemma spec_mnloop (ω : Tape) (T0 : ℕ) :
    Spec prog ω (tMN n inpf T0) 1286 (MNI n inpf len ω T0 0) (TMN n inpf) 1311
      (MNI n inpf len ω T0 (NAv n inpf)) := by
  have hinv : ∀ i ≤ NAv n inpf, ∀ x, MNI n inpf len ω T0 i x →
      x.2 56 = i ∧ x.2 47 = NAv n inpf ∧ x.2 3 = 0 ∧ x.2 2 = 1 := fun i _ x hx => by
    obtain ⟨b2, b3, -, -, -, -, -, b47, -⟩ := gb_basic hx.1; exact ⟨hx.2.2.2.1, b47, b3, b2⟩
  have := loop_gen (P := prog) (ω := ω) 1286 1311 56 47 1288 get_MNh0 get_MNh1 (NAv n inpf) (tMN n inpf T0)
    (fun _ => TbMN n inpf) (MNI n inpf len ω T0) hinv (fun i _ => spec_mnbody hn hfl ω T0 i)
  rw [loopTime_const] at this
  exact this.cast rfl (by unfold TMN; ring)

lemma spec_post (ω : Tape) (T0 : ℕ) (hlen : 5 ≤ len) :
    Spec prog ω T0 1123 (ELI n inpf len ω T0 0) (Tpost n inpf) 1352 (FinO n inpf len ω T0) := by
  have h1 := spec_elloop hn hfl (len := len) ω T0
  have h2 := spec_ela0 (n := n) (inpf := inpf) (len := len) ω (T0 + TEL n inpf) T0
  have h3 := spec_mnloop hn hfl (len := len) ω T0
  have h4 := spec_mna0 (n := n) (inpf := inpf) (len := len) ω (tMN n inpf T0 + TMN n inpf) T0 hlen
  exact (h1.seq (h2.seq (h3.seq h4))).cast rfl (by unfold Tpost; ring)

end Loops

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

def Tpre (n : ℕ) (inpf : ℕ → ℝ) : ℕ :=
  Tpro n + (2 + n * (1 + (210 + n * 20))) + 58 + 41 + 26 + 26 + 38 + (2 + n * (1 + 3)) + 2 +
    (2 + n * (1 + 5)) + 6 + (2 + n * (1 + 9)) + 6 + (2 + n * (1 + (43 + (2 + Mv n inpf * (1 + 38)) + 26 + 1))) + 7

def Tfull (n : ℕ) (inpf : ℕ → ℝ) : ℕ := Tpre n inpf + Tpost n inpf

def lenI (n : ℕ) (inpf : ℕ → ℝ) : ℕ := QB0 n + 1 + ⌊(1 - ind0 (inpf (QB0 n))) * n⌋₊

lemma spec_pre {n : ℕ} {inpf : ℕ → ℝ} (hn0 : inpf 0 = n) (ω : Tape) :
    Spec prog ω 0 0 (fun x => x.1 = inpf ∧ x.2 = fun _ => 0) (Tpre n inpf) 1123
      (ELI n inpf (lenI n inpf) ω (Tpre n inpf) 0) := by
  have A := (spec_prologue inpf hn0 ω).mono (fun x h => h) (fun x h => STInv.of_pre (len := lenI n inpf) x h)
  have B := A.seq (spec_st ω _)
  have C := B.seq ((spec_parA ω _).mono (fun x h => post_st x h) (fun x h => h))
  have D := C.seq (spec_parB ω _)
  have E := D.seq (spec_parC ω _)
  have F := E.seq (spec_parD ω _)
  have G := F.seq (spec_parE ω _)
  have H := G.seq ((spec_nm ω _).mono
    (fun x (h : Core n inpf (lenI n inpf) x ∧ Arr n inpf x ∧ Stat n inpf x ∧ PA n inpf x ∧ PB n inpf x ∧
        PC n inpf x ∧ PD n inpf x ∧ PE n inpf x ∧ x.2 83 = 0 ∧ x.2 60 = 0) =>
      (⟨⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩,
        by rw [h.2.2.2.2.2.2.2.2.1, zero_mul], h.2.2.2.2.2.2.2.2.2⟩ : NMInv n inpf (lenI n inpf) 0 x))
    (fun x h => h))
  have I := H.seq (spec_nma ω _)
  have J := I.seq (spec_rx ω _)
  have K := J.seq (spec_rxa ω _)
  have L := K.seq (spec_hmi ω _)
  have M := L.seq (spec_hmia ω _)
  have N := M.seq (spec_dl ω _)
  have O := N.seq (spec_dla0 ω _ (Tpre n inpf))
  exact O.cast rfl (by unfold Tpre; ring)

lemma spec_all {n : ℕ} {inpf : ℕ → ℝ} (hn : 0 < n) (hn0 : inpf 0 = n)
    (hfl : ∀ i < n, flv n inpf i = 0 ∨ flv n inpf i = 1) (hlen : 5 ≤ lenI n inpf) (ω : Tape) :
    Spec prog ω 0 0 (fun x => x.1 = inpf ∧ x.2 = fun _ => 0) (Tfull n inpf) 1352
      (FinO n inpf (lenI n inpf) ω (Tpre n inpf)) :=
  ((spec_pre hn0 ω).seq ((spec_post hn hfl ω (Tpre n inpf) hlen).cast (Nat.zero_add _).symm rfl)).cast rfl rfl

lemma halted_stay (input : List ℝ) (ω : Tape) (t : ℕ) (hpc : (ramState prog input ω t).pc = 1352) :
    ∀ m, ramState prog input ω (t + m) = ramState prog input ω t := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc, ramState, ih, ramStep_eq prog ω _ _ _ (by rw [hpc]; exact get_fin0)]
    rfl

lemma run_gen {n : ℕ} {inpf : ℕ → ℝ} (hn : 0 < n) (hn0 : inpf 0 = n)
    (hfl : ∀ i < n, flv n inpf i = 0 ∨ flv n inpf i = 1) (hlen : 5 ≤ lenI n inpf) (input : List ℝ)
    (hin : (fun i => input.getD i 0) = inpf) (ω : Tape) :
    ramHalted prog (ramState prog input ω (Tfull n inpf)) ∧
      ∀ T, Tfull n inpf ≤ T →
        (ramState prog input ω T).R (lenI n inpf) =
            OutG n inpf (WcF n inpf ω (Tpre n inpf)) (ScF n inpf ω (Tpre n inpf)) * (reim n inpf n).1 ∧
        (ramState prog input ω T).R (lenI n inpf + 1) =
            OutG n inpf (WcF n inpf ω (Tpre n inpf)) (ScF n inpf ω (Tpre n inpf)) * (reim n inpf n).2 := by
  obtain ⟨R', N', e, hq⟩ := spec_all hn hn0 hfl hlen ω (fun i => input.getD i 0) (fun _ => 0) ⟨hin, rfl⟩
  have hs : ramState prog input ω (Tfull n inpf) = ⟨1352, R', N'⟩ := by
    rw [show Tfull n inpf = 0 + Tfull n inpf by omega, ramState_add]; exact e
  have hpc : (ramState prog input ω (Tfull n inpf)).pc = 1352 := by rw [hs]
  refine ⟨Or.inr (by rw [hpc]; exact get_fin0), fun T hT => ?_⟩
  rw [show T = Tfull n inpf + (T - Tfull n inpf) by omega, halted_stay input ω _ hpc, hs]
  exact hq

end TFIMPhaseDiagram.Classical.M11

end
end
section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15P TFIMPhaseDiagram.Classical.MF
  TFIMPhaseDiagram.Classical.MI

lemma lenI_eq {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (h η : Fin n → ℝ) (ε δ : ℝ) (q : Query n) :
    (encodeInput J h η ε δ q).length = lenI n (inp J h η ε δ q) := by
  rw [enc_len, lenI, inp_tag]
  cases q <;> norm_num [qtag, qlen, ind0]

lemma flv_01 {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (h η : Fin n → ℝ) (ε δ : ℝ) (q : Query n) :
    ∀ i < n, flv n (inp J h η ε δ q) i = 0 ∨ flv n (inp J h η ε δ q) i = 1 := by
  intro i hi
  have hc : cf n (inp J h η ε δ q) i = qval q i := inp_q J h η ε δ q i hi
  have ht : tg n (inp J h η ε δ q) = qtag q := inp_tag J h η ε δ q
  unfold flv; rw [hc, ht]
  cases q with
  | partition => left; norm_num [qtag, qval, ind2]
  | xSubset S => simp only [qval, dif_pos hi, qtag, ind2]; split_ifs <;> norm_num
  | pauli P => simp only [qval, dif_pos hi, qtag, ind2]; cases P ⟨i, hi⟩ <;> norm_num [pauliCode]

lemma lenI_ge {n : ℕ} (hn : 0 < n) (inpf : ℕ → ℝ) : 5 ≤ lenI n inpf := by
  unfold lenI QB0; omega

theorem prog_run (n : ℕ) (hn : 0 < n) (J : Matrix (Fin n) (Fin n) ℝ) (h η : Fin n → ℝ) (ε δ : ℝ)
    (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (hδ1 : δ < 1) (q : Query n) :
    let input := encodeInput J h η ε δ q
    let inpf := inp J h η ε δ q
    ∃ (Tf : ℕ) (τ : ℕ → ℕ), Tf = Tfull n inpf ∧ τ = τC n inpf (Tpre n inpf) ∧ (∀ c, τ c + Tch n inpf + 1 ≤ τ (c + 1)) ∧
      ∀ ω : Tape, ramHalted prog (ramState prog input ω Tf) ∧
        ∀ T, Tf ≤ T →
          (ramState prog input ω T).R input.length =
              OutG n inpf (fun c => Wv n inpf (chFin n inpf (cfC n inpf c) (scC n inpf c) ω (τ c)))
                (fun c => MSGv n inpf (chFin n inpf (cfC n inpf c) (scC n inpf c) ω (τ c))) *
              (reim n inpf n).1 ∧
          (ramState prog input ω T).R (input.length + 1) =
              OutG n inpf (fun c => Wv n inpf (chFin n inpf (cfC n inpf c) (scC n inpf c) ω (τ c)))
                (fun c => MSGv n inpf (chFin n inpf (cfC n inpf c) (scC n inpf c) ω (τ c))) *
              (reim n inpf n).2 := by
  intro input inpf
  refine ⟨Tfull n inpf, τC n inpf (Tpre n inpf), rfl, rfl, fun c => τC_gap n inpf _ c, fun ω => ?_⟩
  obtain ⟨hh, hout⟩ := run_gen hn (inp_n J h η ε δ q) (flv_01 J h η ε δ q) (lenI_ge hn _) input rfl ω
  refine ⟨hh, fun T hT => ?_⟩
  rw [lenI_eq J h η ε δ q]
  exact hout T hT

end TFIMPhaseDiagram.Classical.M11

end
end
end

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
open TFIMPhaseDiagram.Classical
theorem solution :
  ∃ (P : RAMProgram) (C d : ℕ), Admissible P ∧ 0 < C ∧
    ∀ (n : ℕ), 0 < n → ∀ (J : Matrix (Fin n) (Fin n) ℝ), J.IsSymm →
    ∀ (h η : Fin n → ℝ), spectralWidth J * alpha (minField η) ≤ 1 →
    (∀ (M : ℕ), 3 ≤ M →
      ∀ (K : Fin n → CycleParameters M) (w : Fin n → Fin M → Field),
      (∀ i, ValidCycle (K i) (w i)) →
      ∀ η0 : ℝ, 0 ≤ η0 → (∀ i, BoundedCycle η0 (K i)) →
      ∀ (lam : ℝ), 0 ≤ lam → lam ≤ 1 →
        lam * spectralWidth J * alphaMesh M η0 < 1 →
        ∀ ε' : ℝ, 0 < ε' → ε' < 1 →
          ∀ t : ℕ, (t : ℝ) ≥ 2 * (1 / (1 - lam * spectralWidth J * alphaMesh M η0)) * n *
              Real.log ((annealingLength J : ℝ) / ε') →
            tv (systemRun K w J lam (systemBase K w) t) (systemTilt K w J lam) ≤ ε') →
    ∀ (ε δ : ℝ), 0 < ε → ε < 1 → 0 < δ → δ < 1 →
    ∀ q : Query n,
      ∃ M : ℕ, 3 ≤ M ∧
        (M : ℝ) ≥ trotterConstant J h * ((trotterConstant J h + 1) * n + 2 * ∑ i, |η i|) / (ε / 4) ∧
        (M : ℝ) ≥ 15 * max ((n : ℝ) * (rowNorm J + maxField h + maxField η) / (ε / 2))
          (Real.sqrt (((n : ℝ) * (rowNorm J + maxField h + maxField η)) ^ 3 / (ε / 2))) ∧
        let input := encodeInput J h η ε δ q
        let budget := goalBudget C d J h η ε δ
        let output := ramOutput P input budget
        HaltsWithin P input budget ∧ Measurable output ∧
          1 - δ ≤ MatMulTimeLP.tapeLaw.real {ω | GoodOutput (ε / 2) q (output ω) (trotterTarget J h η M q)} := by
  obtain ⟨C, d, hC, hT⟩ := M11.time_bound
  refine ⟨M11.prog, C, d, M11.prog_adm, hC, ?_⟩
  intro n hn J hJ h η hspec Hmix ε δ hε hε1 hδ hδ1 q
  obtain ⟨h3, hM1, hM2⟩ := M11.M_bounds n hn J h η ε δ hε hε1 hδ hδ1 q
  refine ⟨M11.Mv n (MI.inp J h η ε δ q), h3, hM1, hM2, ?_⟩
  obtain ⟨Tf, τ, hTf, -, hτ, hrun⟩ := M11.prog_run n hn J h η ε δ hε hε1 hδ hδ1 q
  have hb : Tf + 1 ≤ goalBudget C d J h η ε δ := by
    rw [hTf]; unfold M11.Tfull M11.Tpre; exact hT n hn J h η ε δ hε hε1 hδ hδ1 q
  obtain ⟨hmeas, hprob⟩ := M11.prob_final n hn J hJ h η hspec Hmix ε δ hε hε1 hδ hδ1 q τ hτ
  have hout : ramOutput M11.prog (encodeInput J h η ε δ q) (goalBudget C d J h η ε δ) =
      fun ω => (⟨M11.OutG n (MI.inp J h η ε δ q)
          (fun c => M11.Wv n (MI.inp J h η ε δ q) (M11.chFin n (MI.inp J h η ε δ q)
            (M11.cfC n (MI.inp J h η ε δ q) c) (M11.scC n (MI.inp J h η ε δ q) c) ω (τ c)))
          (fun c => M11.MSGv n (MI.inp J h η ε δ q) (M11.chFin n (MI.inp J h η ε δ q)
            (M11.cfC n (MI.inp J h η ε δ q) c) (M11.scC n (MI.inp J h η ε δ q) c) ω (τ c))) *
            (M11.reim n (MI.inp J h η ε δ q) n).1,
        M11.OutG n (MI.inp J h η ε δ q)
          (fun c => M11.Wv n (MI.inp J h η ε δ q) (M11.chFin n (MI.inp J h η ε δ q)
            (M11.cfC n (MI.inp J h η ε δ q) c) (M11.scC n (MI.inp J h η ε δ q) c) ω (τ c)))
          (fun c => M11.MSGv n (MI.inp J h η ε δ q) (M11.chFin n (MI.inp J h η ε δ q)
            (M11.cfC n (MI.inp J h η ε δ q) c) (M11.scC n (MI.inp J h η ε δ q) c) ω (τ c))) *
            (M11.reim n (MI.inp J h η ε δ q) n).2⟩ : ℂ) := by
    funext ω
    obtain ⟨-, hr⟩ := hrun ω
    obtain ⟨h1, h2⟩ := hr (goalBudget C d J h η ε δ) (by omega)
    apply Complex.ext
    · simp only [ramOutput]; exact h1
    · simp only [ramOutput]; exact h2
  refine ⟨fun ω => ⟨Tf, hb, (hrun ω).1⟩, ?_, ?_⟩
  · rw [hout]; exact hmeas
  · rw [hout]; exact hprob

