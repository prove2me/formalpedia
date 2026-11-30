-- Prove2me | Definitions.hex_95.hex_31.Def_TFIMPhaseDiagram_Classical_M11L_G_CH34
-- name    : TFIMPhaseDiagram_Classical_M11L_G_CH34
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T07:38:20.011688+00:00
-- url     : https://prove2.me/theorems/9531269c-b353-5cf7-a786-cd09420455c7
-- title:
--   Theorem 11 program verification, module G_CH34
-- statement:
--   Library module `G_CH34` of the machine-checked verification of the real-RAM program behind Theorem 11 (computational phase diagram of the transverse-field Ising model): the Proposition 15 cycle sampler, the main program, Hoare-style step-exact specifications of its blocks and loops, the law of the block-Glauber chain it runs, and the probabilistic accuracy analysis. The module consists of definitions and fully proved supporting lemmas; it states no open problems.
-- source:
--   A computational phase diagram for the transverse field Ising model, Theorem 11 (proof, pp. 10-11), Propositions 8, 15, 16 and Theorem 12

import Definitions.hex_bf.hex_48.Def_TFIMPhaseDiagram_Classical_M11L_CH2bF
import Definitions.hex_55.hex_c4.Def_TFIMPhaseDiagram_Classical_M11L_CH2b2a
import Definitions.hex_db.hex_6b.Def_TFIMPhaseDiagram_Classical_M11L_CH2b2b1
import Definitions.hex_31.hex_9a.Def_TFIMPhaseDiagram_Classical_M11L_CH2b2b2
import Definitions.hex_29.hex_d1.Def_TFIMPhaseDiagram_Classical_M11L_CH2a
section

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

lemma spec_c1 {len cfp : ℕ} {sc : ℝ} {ret : ℕ} {x0 : Regs} (hx0 : ChainPre n inpf len cfp sc ret x0)
    (ω : Tape) (tb j : ℕ) (X : ℕ → ℕ → ℝ) (a b su : ℝ) (s : ℕ) (hs : ⌊(a + b - |a - b|) / 2⌋₊ = s)
    (hsn : s < n) :
    Spec prog ω tb 1396 (fun x => Cpre n inpf x0 X j x ∧ x.1 2 = a ∧ x.1 9 = b ∧ x.1 7 = |a - b| ∧ x.1 15 = su)
      31 1427 (FLst n inpf x0 cfp X j s su 0) := by
  refine blk split_chb0c1 str_chb0c1 prelen_chb0c1 len_chb0c1 _ _ _ ?_
  intro R N h
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := spec_c1_restA n inpf hx0 ω tb j X a b su s hs hsn R N h
  obtain ⟨b1, b2, b3⟩ := spec_c1_restB1 n inpf hx0 ω tb j X a b su s hs hsn R N h
  obtain ⟨b4, b5, b6⟩ := spec_c1_restB2 n inpf hx0 ω tb j X a b su s hs hsn R N h
  exact ⟨spec_c1_cpre n inpf hx0 ω tb j X a b su s hs hsn R N h, a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5, b6⟩

end CH2
end TFIMPhaseDiagram.Classical.M11

end
end
section

end
section

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15P TFIMPhaseDiagram.Classical.MF
  TFIMPhaseDiagram.Classical.MI

section CH3
variable (n : ℕ) (inpf : ℕ → ℝ)

def FJst (x0 : Regs) (cfp : ℕ) (X : ℕ → ℕ → ℝ) (j s : ℕ) (su : ℝ) (kk j' : ℕ) (x : Regs) : Prop :=
  FLst n inpf x0 cfp X j s su kk x ∧ x.2 61 = j' ∧ x.1 5 = ∑ i ∈ Finset.range j', Jf n inpf s i * X i kk

lemma Cpre.gf {len cfp : ℕ} {sc : ℝ} {ret : ℕ} {x0 : Regs} (hx0 : ChainPre n inpf len cfp sc ret x0)
    {X : ℕ → ℕ → ℝ} {j : ℕ} {x : Regs} (h : Cpre n inpf x0 X j x) :
    GF n inpf cfp sc ret (fun i => x0.1 (cfp + i)) x := gf_of n inpf hx0 h.1

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
lemma spec_fjb {len cfp : ℕ} {sc : ℝ} {ret : ℕ} {x0 : Regs} (hx0 : ChainPre n inpf len cfp sc ret x0)
    (ω : Tape) (tb : ℕ) (X : ℕ → ℕ → ℝ) (j s : ℕ) (su : ℝ) (hsn : s < n) (kk j' : ℕ) (hkk : kk < Mv n inpf) (hj' : j' < n) :
    Spec prog ω tb 1433 (FJst n inpf x0 cfp X j s su kk j') 9 1442
      (FJst n inpf x0 cfp X j s su kk (j' + 1)) := by
  refine blk split_FJb0 str_FJb0 prelen_FJb0 len_FJb0 _ _ _ ?_
  rintro R N ⟨⟨⟨hfr, h57, h2, h3, hrows⟩, f58, f72, f73, f59, f64, fH0, fH1, fH2, fH3, f9, f8, fst⟩, f61, f5⟩
  obtain ⟨g26, g27, g35, g38, g39, g40, g41, g42, g49, g67, g68, g70, g71, g79, g80, g81, rowx, rowj, g14, g28, jf, ae, hm, zf, cf⟩ := gf_of n inpf hx0 hfr
  dsimp only at *
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  have hlb : 3 ≤ QB0 n ∧ 4 ≤ T2 n ∧ 64 ≤ INB n ∧ 67 ≤ JB n ∧ 67 ≤ HBS n ∧ 67 ≤ EBS n ∧ 67 ≤ QB n ∧ 68 ≤ AE n ∧ 68 ≤ FLF n ∧ 68 ≤ FL0 n ∧ 68 ≤ ZF n ∧ 68 ≤ HM n ∧ 68 ≤ XB n := by clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega
  have hHB := HBv_eq n inpf
  have hcp := hx0.cfp_lt
  have hcg := hx0.cfp_ge
  have hjf : R (JB n + s * n + j') = Jf n inpf s j' := jf s hsn j' hj'
  have hrx : N (100 + j') = XB n + j' * Mv n inpf := rowx j' hj'
  have hrow : R (XB n + j' * Mv n inpf + kk) = X j' kk := hrows j' hj' kk hkk
  simp (config := {maxSteps := 4000000}) (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hsn hkk hHB hcp hcg hjf hrx hrow; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrx hrow; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrx hrow ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrx hrow hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrx hrow hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrx hrow hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrx hrow ha hk this; omega) | omega) only [b_FJb0, List.cons_append, List.nil_append,
    runList, stepI, Function.update_self, Function.update_of_ne, g26, g27, g35, g38, g39, g40, g41, g42, g49, g67, g68, g70, g71, g79, g80, g81, g14, g28, h57, h2, h3, f58, f72, f73, f59, f64, fH0, fH1, fH2, fH3, f9, f8, f61, f5, hjf, hrx, hrow]
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine FrCh.trans n inpf hfr ⟨fun r hr => ?_, fun r hr => ?_⟩
    · unfold chModN at hr; dsimp only; (try simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hsn hkk hHB hcp hcg hjf hrx hrow; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrx hrow; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrx hrow ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrx hrow hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrx hrow hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrx hrow hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrx hrow ha hk this; omega) | omega) only [Function.update_of_ne])
    · unfold chModR at hr; dsimp only; (try simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hsn hkk hHB hcp hcg hjf hrx hrow; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrx hrow; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrx hrow ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrx hrow hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrx hrow hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrx hrow hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrx hrow ha hk this; omega) | omega) only [Function.update_of_ne])
  all_goals try trivial
  all_goals try (dsimp only; simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hsn hkk hHB hcp hcg hjf hrx hrow; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrx hrow; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrx hrow ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrx hrow hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrx hrow hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrx hrow hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrx hrow ha hk this; omega) | omega) only [Function.update_self, Function.update_of_ne, g26, g27, g35, g38, g39, g40, g41, g42, g49, g67, g68, g70, g71, g79, g80, g81, g14, g28, h57, h2, h3, f58, f72, f73, f59, f64, fH0, fH1, fH2, fH3, f9, f8, f61, f5, hjf, hrx, hrow]; done)
  all_goals try (intro a ha k hk; have := row_lt ha hk; dsimp only; (try simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hsn hkk hHB hcp hcg hjf hrx hrow; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrx hrow; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrx hrow ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrx hrow hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrx hrow hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrx hrow hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrx hrow ha hk this; omega) | omega) only [Function.update_of_ne]); exact hrows a ha k hk)
  all_goals try (intro k hk; have := fst k hk; dsimp only; (try simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hsn hkk hHB hcp hcg hjf hrx hrow; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrx hrow; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrx hrow ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrx hrow hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrx hrow hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrx hrow hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrx hrow ha hk this; omega) | omega) only [Function.update_of_ne]); exact this)
  all_goals (dsimp only; simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hsn hkk hHB hcp hcg hjf hrx hrow; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrx hrow; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrx hrow ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrx hrow hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrx hrow hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrx hrow hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrx hrow ha hk this; omega) | omega) only [Function.update_self, Function.update_of_ne, Finset.sum_range_succ])

lemma spec_fj {len cfp : ℕ} {sc : ℝ} {ret : ℕ} {x0 : Regs} (hx0 : ChainPre n inpf len cfp sc ret x0)
    (ω : Tape) (tb : ℕ) (X : ℕ → ℕ → ℝ) (j s : ℕ) (su : ℝ) (hsn : s < n) (kk : ℕ) (hkk : kk < Mv n inpf) :
    Spec prog ω tb 1431 (FJst n inpf x0 cfp X j s su kk 0) (2 + n * (1 + 10)) 1443
      (FJst n inpf x0 cfp X j s su kk n) := by
  have hinv : ∀ i ≤ n, ∀ x, FJst n inpf x0 cfp X j s su kk i x → x.2 61 = i ∧ x.2 26 = n ∧ x.2 3 = 0 ∧ x.2 2 = 1 :=
    fun i _ x hx => ⟨hx.2.1, (Cpre.gf n inpf hx0 hx.1.1).n26, hx.1.1.2.2.2.1, hx.1.1.2.2.1⟩
  have hbody : ∀ i < n, Spec prog ω (tau tb (fun _ => 10) i + 1) 1433 (FJst n inpf x0 cfp X j s su kk i) 10 1431
      (FJst n inpf x0 cfp X j s su kk (i + 1)) := by
    intro i hi
    have hj : Spec prog ω (tau tb (fun _ => 10) i + 1 + 9) 1442 (FJst n inpf x0 cfp X j s su kk (i + 1)) 1 1431
        (FJst n inpf x0 cfp X j s su kk (i + 1)) :=
      Spec.jmp _ 1442 1431 get_FJb1 _ (fun x hx => ⟨hx.1.1.2.2.2.1, hx.1.1.2.2.1⟩)
    exact Spec.seq' (spec_fjb n inpf hx0 ω _ X j s su hsn kk i hkk hi) hj (by norm_num)
  have := loop_gen (P := prog) (ω := ω) 1431 1443 61 26 1433 get_FJh0 get_FJh1 n tb (fun _ => 10)
    (FJst n inpf x0 cfp X j s su kk) hinv hbody
  rwa [loopTime_const] at this

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
lemma spec_flb {len cfp : ℕ} {sc : ℝ} {ret : ℕ} {x0 : Regs} (hx0 : ChainPre n inpf len cfp sc ret x0)
    (ω : Tape) (tb : ℕ) (X : ℕ → ℕ → ℝ) (j s : ℕ) (su : ℝ) (hsn : s < n) (kk : ℕ) :
    Spec prog ω tb 1429 (FLst n inpf x0 cfp X j s su kk) 2 1431
      (FJst n inpf x0 cfp X j s su kk 0) := by
  refine blk split_FL_b0 str_FL_b0 prelen_FL_b0 len_FL_b0 _ _ _ ?_
  rintro R N ⟨⟨hfr, h57, h2, h3, hrows⟩, f58, f72, f73, f59, f64, fH0, fH1, fH2, fH3, f9, f8, fst⟩
  obtain ⟨g26, g27, g35, g38, g39, g40, g41, g42, g49, g67, g68, g70, g71, g79, g80, g81, rowx, rowj, g14, g28, jf, ae, hm, zf, cf⟩ := gf_of n inpf hx0 hfr
  dsimp only at *
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  have hlb : 3 ≤ QB0 n ∧ 4 ≤ T2 n ∧ 64 ≤ INB n ∧ 67 ≤ JB n ∧ 67 ≤ HBS n ∧ 67 ≤ EBS n ∧ 67 ≤ QB n ∧ 68 ≤ AE n ∧ 68 ≤ FLF n ∧ 68 ≤ FL0 n ∧ 68 ≤ ZF n ∧ 68 ≤ HM n ∧ 68 ≤ XB n := by clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega
  have hHB := HBv_eq n inpf
  have hcp := hx0.cfp_lt
  have hcg := hx0.cfp_ge
  simp (config := {maxSteps := 4000000}) (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hsn hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg ha hk this; omega) | omega) only [b_FL_b0, List.cons_append, List.nil_append,
    runList, stepI, Function.update_self, Function.update_of_ne, g26, g27, g35, g38, g39, g40, g41, g42, g49, g67, g68, g70, g71, g79, g80, g81, g14, g28, h57, h2, h3, f58, f72, f73, f59, f64, fH0, fH1, fH2, fH3, f9, f8]
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine FrCh.trans n inpf hfr ⟨fun r hr => ?_, fun r hr => ?_⟩
    · unfold chModN at hr; dsimp only; (try simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hsn hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg ha hk this; omega) | omega) only [Function.update_of_ne])
    · unfold chModR at hr; dsimp only; (try simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hsn hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg ha hk this; omega) | omega) only [Function.update_of_ne])
  all_goals try trivial
  all_goals try (dsimp only; simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hsn hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg ha hk this; omega) | omega) only [Function.update_self, Function.update_of_ne, g26, g27, g35, g38, g39, g40, g41, g42, g49, g67, g68, g70, g71, g79, g80, g81, g14, g28, h57, h2, h3, f58, f72, f73, f59, f64, fH0, fH1, fH2, fH3, f9, f8]; done)
  all_goals try (intro a ha k hk; have := row_lt ha hk; dsimp only; (try simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hsn hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg ha hk this; omega) | omega) only [Function.update_of_ne]); exact hrows a ha k hk)
  all_goals try (intro k hk; have := fst k hk; dsimp only; (try simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hsn hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg ha hk this; omega) | omega) only [Function.update_of_ne]); exact this)
  all_goals (dsimp only; simp)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
lemma spec_fja {len cfp : ℕ} {sc : ℝ} {ret : ℕ} {x0 : Regs} (hx0 : ChainPre n inpf len cfp sc ret x0)
    (ω : Tape) (tb : ℕ) (X : ℕ → ℕ → ℝ) (j s : ℕ) (su : ℝ) (hsn : s < n) (kk : ℕ) (hkk : kk < Mv n inpf) :
    Spec prog ω tb 1443 (FJst n inpf x0 cfp X j s su kk n) 14 1457
      (FLst n inpf x0 cfp X j s su (kk + 1)) := by
  refine blk split_FJa0 str_FJa0 prelen_FJa0 len_FJa0 _ _ _ ?_
  rintro R N ⟨⟨⟨hfr, h57, h2, h3, hrows⟩, f58, f72, f73, f59, f64, fH0, fH1, fH2, fH3, f9, f8, fst⟩, f61, f5⟩
  obtain ⟨g26, g27, g35, g38, g39, g40, g41, g42, g49, g67, g68, g70, g71, g79, g80, g81, rowx, rowj, g14, g28, jf, ae, hm, zf, cf⟩ := gf_of n inpf hx0 hfr
  dsimp only at *
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  have hlb : 3 ≤ QB0 n ∧ 4 ≤ T2 n ∧ 64 ≤ INB n ∧ 67 ≤ JB n ∧ 67 ≤ HBS n ∧ 67 ≤ EBS n ∧ 67 ≤ QB n ∧ 68 ≤ AE n ∧ 68 ≤ FLF n ∧ 68 ≤ FL0 n ∧ 68 ≤ ZF n ∧ 68 ≤ HM n ∧ 68 ≤ XB n := by clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega
  have hHB := HBv_eq n inpf
  have hcp := hx0.cfp_lt
  have hcg := hx0.cfp_ge
  have hjf : R (JB n + s * n + s) = Jf n inpf s s := jf s hsn s hsn
  have hrow : R (XB n + s * Mv n inpf + kk) = X s kk := hrows s hsn kk hkk
  simp (config := {maxSteps := 4000000}) (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hsn hkk hHB hcp hcg hjf hrow; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrow; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrow ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrow hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrow hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrow hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrow ha hk this; omega) | omega) only [b_FJa0, List.cons_append, List.nil_append,
    runList, stepI, Function.update_self, Function.update_of_ne, g26, g27, g35, g38, g39, g40, g41, g42, g49, g67, g68, g70, g71, g79, g80, g81, g14, g28, h57, h2, h3, f58, f72, f73, f59, f64, fH0, fH1, fH2, fH3, f9, f8, f61, f5, hjf, hrow]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine FrCh.trans n inpf hfr ⟨fun r hr => ?_, fun r hr => ?_⟩
    · unfold chModN at hr; dsimp only; (try simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hsn hkk hHB hcp hcg hjf hrow; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrow; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrow ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrow hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrow hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrow hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrow ha hk this; omega) | omega) only [Function.update_of_ne])
    · unfold chModR at hr; dsimp only; (try simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hsn hkk hHB hcp hcg hjf hrow; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrow; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrow ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrow hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrow hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrow hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrow ha hk this; omega) | omega) only [Function.update_of_ne])
  all_goals try trivial
  all_goals try (dsimp only; simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hsn hkk hHB hcp hcg hjf hrow; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrow; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrow ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrow hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrow hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrow hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrow ha hk this; omega) | omega) only [Function.update_self, Function.update_of_ne, g26, g27, g35, g38, g39, g40, g41, g42, g49, g67, g68, g70, g71, g79, g80, g81, g14, g28, h57, h2, h3, f58, f72, f73, f59, f64, fH0, fH1, fH2, fH3, f9, f8, f61, f5, hjf, hrow]; done)
  all_goals try (intro a ha k hk; have := row_lt ha hk; dsimp only; (try simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hsn hkk hHB hcp hcg hjf hrow; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrow; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrow ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrow hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrow hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrow hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrow ha hk this; omega) | omega) only [Function.update_of_ne]); exact hrows a ha k hk)
  all_goals try (dsimp only; simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hsn hkk hHB hcp hcg hjf hrow; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrow; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrow ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrow hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrow hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrow hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrow ha hk this; omega) | omega) only [Function.update_self, Function.update_of_ne, f64]; omega)
  all_goals (intro k hk; rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl)
  all_goals try (obtain ⟨e0, e1⟩ := fst k hk; constructor <;> (dsimp only; simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hsn hkk hHB hcp hcg hjf hrow; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrow; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrow ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrow hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrow hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrow hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrow ha hk this; omega) | omega) only [Function.update_of_ne]) <;> assumption)
  all_goals (refine ⟨?_, ?_⟩ <;> dsimp only <;> simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hsn hkk hHB hcp hcg hjf hrow; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrow; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrow ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrow hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrow hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrow hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hcp hcg hjf hrow ha hk this; omega) | omega) only [Function.update_self, Function.update_of_ne, fld])

lemma spec_fl {len cfp : ℕ} {sc : ℝ} {ret : ℕ} {x0 : Regs} (hx0 : ChainPre n inpf len cfp sc ret x0)
    (ω : Tape) (tb : ℕ) (X : ℕ → ℕ → ℝ) (j s : ℕ) (su : ℝ) (hsn : s < n) :
    Spec prog ω tb 1427 (FLst n inpf x0 cfp X j s su 0) (2 + Mv n inpf * (1 + (19 + 11 * n))) 1458
      (FLst n inpf x0 cfp X j s su (Mv n inpf)) := by
  have hinv : ∀ i ≤ Mv n inpf, ∀ x, FLst n inpf x0 cfp X j s su i x →
      x.2 59 = i ∧ x.2 27 = Mv n inpf ∧ x.2 3 = 0 ∧ x.2 2 = 1 :=
    fun i _ x hx => ⟨hx.2.2.2.2.1, (Cpre.gf n inpf hx0 hx.1).n27, hx.1.2.2.2.1, hx.1.2.2.1⟩
  have hbody : ∀ i < Mv n inpf, Spec prog ω (tau tb (fun _ => 19 + 11 * n) i + 1) 1429
      (FLst n inpf x0 cfp X j s su i) (19 + 11 * n) 1427 (FLst n inpf x0 cfp X j s su (i + 1)) := by
    intro i hi
    set t0 := tau tb (fun _ => 19 + 11 * n) i + 1
    have h1 := spec_flb n inpf hx0 ω t0 X j s su hsn i
    have h2 := spec_fj n inpf hx0 ω (t0 + 2) X j s su hsn i hi
    have h3 := spec_fja n inpf hx0 ω (t0 + 2 + (2 + n * (1 + 10))) X j s su hsn i hi
    have h4 : Spec prog ω (t0 + 2 + (2 + n * (1 + 10)) + 14) 1457 (FLst n inpf x0 cfp X j s su (i + 1)) 1 1427
        (FLst n inpf x0 cfp X j s su (i + 1)) :=
      Spec.jmp _ 1457 1427 get_FJa1 _ (fun x hx => ⟨hx.1.2.2.2.1, hx.1.2.2.1⟩)
    exact (h1.seq (h2.seq (h3.seq h4))).cast rfl (by ring)
  have := loop_gen (P := prog) (ω := ω) 1427 1458 59 27 1429 get_FL_h0 get_FL_h1 (Mv n inpf) tb
    (fun _ => 19 + 11 * n) (FLst n inpf x0 cfp X j s su) hinv hbody
  rwa [loopTime_const] at this

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
lemma spec_fla {len cfp : ℕ} {sc : ℝ} {ret : ℕ} {x0 : Regs} (hx0 : ChainPre n inpf len cfp sc ret x0)
    (ω : Tape) (tb : ℕ) (X : ℕ → ℕ → ℝ) (j s : ℕ) (su : ℝ) (hsn : s < n) :
    Spec prog ω tb 1458 (FLst n inpf x0 cfp X j s su (Mv n inpf)) 2 1460
      (fun x => FLst n inpf x0 cfp X j s su (Mv n inpf) x ∧ x.2 24 = HBv n inpf ∧ x.2 25 = XB n + n * Mv n inpf) := by
  refine blk split_FL_a0 str_FL_a0 prelen_FL_a0 len_FL_a0 _ _ _ ?_
  rintro R N ⟨⟨hfr, h57, h2, h3, hrows⟩, f58, f72, f73, f59, f64, fH0, fH1, fH2, fH3, f9, f8, fst⟩
  obtain ⟨g26, g27, g35, g38, g39, g40, g41, g42, g49, g67, g68, g70, g71, g79, g80, g81, rowx, rowj, g14, g28, jf, ae, hm, zf, cf⟩ := gf_of n inpf hx0 hfr
  dsimp only at *
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  have hlb : 3 ≤ QB0 n ∧ 4 ≤ T2 n ∧ 64 ≤ INB n ∧ 67 ≤ JB n ∧ 67 ≤ HBS n ∧ 67 ≤ EBS n ∧ 67 ≤ QB n ∧ 68 ≤ AE n ∧ 68 ≤ FLF n ∧ 68 ≤ FL0 n ∧ 68 ≤ ZF n ∧ 68 ≤ HM n ∧ 68 ≤ XB n := by clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega
  have hHB := HBv_eq n inpf
  have hcp := hx0.cfp_lt
  have hcg := hx0.cfp_ge
  simp (config := {maxSteps := 4000000}) (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hsn hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg ha hk this; omega) | omega) only [b_FL_a0, List.cons_append, List.nil_append,
    runList, stepI, Function.update_self, Function.update_of_ne, g26, g27, g35, g38, g39, g40, g41, g42, g49, g67, g68, g70, g71, g79, g80, g81, g14, g28, h57, h2, h3, f58, f72, f73, f59, f64, fH0, fH1, fH2, fH3, f9, f8, Nat.add_zero]
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine FrCh.trans n inpf hfr ⟨fun r hr => ?_, fun r hr => ?_⟩
    · unfold chModN at hr; dsimp only; (try simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hsn hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg ha hk this; omega) | omega) only [Function.update_of_ne])
    · unfold chModR at hr; dsimp only; (try simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hsn hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg ha hk this; omega) | omega) only [Function.update_of_ne])
  all_goals try trivial
  all_goals try (dsimp only; simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hsn hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg ha hk this; omega) | omega) only [Function.update_self, Function.update_of_ne, g26, g27, g35, g38, g39, g40, g41, g42, g49, g67, g68, g70, g71, g79, g80, g81, g14, g28, h57, h2, h3, f58, f72, f73, f59, f64, fH0, fH1, fH2, fH3, f9, f8, Nat.add_zero]; done)
  all_goals try (intro a ha k hk; have := row_lt ha hk; dsimp only; (try simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hsn hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg ha hk this; omega) | omega) only [Function.update_of_ne]); exact hrows a ha k hk)
  all_goals try (intro k hk; have := fst k hk; dsimp only; (try simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hsn hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hHB hcp hcg ha hk this; omega) | omega) only [Function.update_of_ne]); exact this)

end CH3
end TFIMPhaseDiagram.Classical.M11

end
end


