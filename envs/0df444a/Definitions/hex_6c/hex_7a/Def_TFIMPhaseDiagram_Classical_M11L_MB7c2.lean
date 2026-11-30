-- Prove2me | Definitions.hex_6c.hex_7a.Def_TFIMPhaseDiagram_Classical_M11L_MB7c2
-- name    : TFIMPhaseDiagram_Classical_M11L_MB7c2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T03:10:51.220799+00:00
-- url     : https://prove2.me/theorems/6c7ada6f-1517-5372-a658-053c9c4bf647
-- title:
--   Theorem 11 program verification, module MB7c2
-- statement:
--   Library module `MB7c2` of the machine-checked verification of the real-RAM program behind Theorem 11 (computational phase diagram of the transverse-field Ising model): the Proposition 15 cycle sampler, the main program, Hoare-style step-exact specifications of its blocks and loops, the law of the block-Glauber chain it runs, and the probabilistic accuracy analysis. The module consists of definitions and fully proved supporting lemmas; it states no open problems.
-- source:
--   A computational phase diagram for the transverse field Ising model, Theorem 11 (proof, pp. 10-11), Propositions 8, 15, 16 and Theorem 12

import Definitions.hex_b8.hex_e3.Def_TFIMPhaseDiagram_Classical_M11L_G_MB567

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15P TFIMPhaseDiagram.Classical.MF
  TFIMPhaseDiagram.Classical.MI

def PWrest (n : ℕ) (inpf : ℕ → ℝ) (i : ℕ) (k : ℕ) (x : Regs) : Prop :=
  x.2 59 = k ∧
    x.1 44 = Tm n inpf i 0 0 ∧ x.1 45 = Tm n inpf i 0 1 ∧ x.1 46 = Tm n inpf i 1 0 ∧ x.1 47 = Tm n inpf i 1 1 ∧
    x.1 40 = (Tm n inpf i ^ k) 0 0 ∧ x.1 41 = (Tm n inpf i ^ k) 0 1 ∧ x.1 42 = (Tm n inpf i ^ k) 1 0 ∧
    x.1 43 = (Tm n inpf i ^ k) 1 1

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
lemma spec_pwb_r {n : ℕ} {inpf : ℕ → ℝ} {len : ℕ} (ω : Tape) (t : ℕ) (i : ℕ) (k : ℕ) :
    ∀ R N, PWInv n inpf len i k (R, N) → PWrest n inpf i (k + 1) ((runList b_PWb0 ω t ⟨1051, R, N⟩).R, (runList b_PWb0 ω t ⟨1051, R, N⟩).N) := by
  rintro R N ⟨⟨⟨⟨⟨k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, copy, r10, r11, r49, r50, r51⟩, ⟨rowj, r25, r26, r27, ae, flf, zf, fl0⟩, ⟨a43, a29, a30, a12⟩, ⟨b27, b48, b28, b32, b44, b31⟩, ⟨c46, c45, c57⟩, ⟨d48, d49⟩, ⟨e47, e39, e52, e87, e58, e33⟩⟩, ⟨m41, m50, m51, m42, rowx⟩, hm⟩, k60, r21, r22⟩, k59, t44, t45, t46, t47, p40, p41, p42, p43⟩
  try dsimp only at *
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  obtain ⟨mp0, mp1, mp2, mp3⟩ := mpow_succ (Tm n inpf i) k
  simp (config := {maxSteps := 4000000}) (disch := first | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | omega) only [b_PWb0, List.cons_append,
    List.nil_append, runList, stepI, Function.update_self, Function.update_of_ne, k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, r10, r11, r49, r50, r51, r25, r26, r27, a43, a29, a30, a12, b27, b48, b28, b32, b44, b31, c46, c45, c57, d48, d49, e47, e39, e52, e87, e58, e33, m41, m50, m51, m42, k60, r21, r22, k59, t44, t45, t46, t47, p40, p41, p42, p43, mp0, mp1, mp2, mp3]
  unfold PWrest
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try dsimp only
  all_goals try (simp (disch := first | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | omega) only [Function.update_self, Function.update_of_ne, k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, r10, r11, r49, r50, r51, r25, r26, r27, a43, a29, a30, a12, b27, b48, b28, b32, b44, b31, c46, c45, c57, d48, d49, e47, e39, e52, e87, e58, e33, m41, m50, m51, m42, k60, r21, r22, k59, t44, t45, t46, t47, p40, p41, p42, p43, mp0, mp1, mp2, mp3]; done)
  all_goals try (intro a ha; (try simp (disch := first | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | omega) only [Function.update_of_ne]); first | exact copy a ha | exact rowj a ha | exact ae a ha | exact flf a ha | exact zf a ha | exact fl0 a ha)
  all_goals try (simp (disch := first | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | omega) only [Function.update_self, Function.update_of_ne, k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40, k70, k71, r10, r11, r49, r50, r51, r25, r26, r27, a43, a29, a30, a12, b27, b48, b28, b32, b44, b31, c46, c45, c57, d48, d49, e47, e39, e52, e87, e58, e33, m41, m50, m51, m42, k60, r21, r22, k59, t44, t45, t46, t47, p40, p41, p42, p43, mp0, mp1, mp2, mp3, Tm] <;> (first | rfl | ring1 | omega))
  all_goals try (intro k hk; (try simp (disch := first | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | omega) only [Function.update_of_ne]); exact rowx k hk)
  all_goals try (intro k hk; (try simp (disch := first | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | omega) only [Function.update_of_ne]); exact hm k hk)

end TFIMPhaseDiagram.Classical.M11


