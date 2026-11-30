-- Prove2me | Definitions.hex_bf.hex_48.Def_TFIMPhaseDiagram_Classical_M11L_CH2bF
-- name    : TFIMPhaseDiagram_Classical_M11L_CH2bF
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T07:15:10.880311+00:00
-- url     : https://prove2.me/theorems/bf48ab09-3143-5d67-ad3c-807797a8a710
-- title:
--   Theorem 11 program verification, module CH2bF
-- statement:
--   Library module `CH2bF` of the machine-checked verification of the real-RAM program behind Theorem 11 (computational phase diagram of the transverse-field Ising model): the Proposition 15 cycle sampler, the main program, Hoare-style step-exact specifications of its blocks and loops, the law of the block-Glauber chain it runs, and the probabilistic accuracy analysis. The module consists of definitions and fully proved supporting lemmas; it states no open problems.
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
lemma spec_c1_cpre {len cfp : ℕ} {sc : ℝ} {ret : ℕ} {x0 : Regs} (hx0 : ChainPre n inpf len cfp sc ret x0)
    (ω : Tape) (tb j : ℕ) (X : ℕ → ℕ → ℝ) (a b su : ℝ) (s : ℕ) (hs : ⌊(a + b - |a - b|) / 2⌋₊ = s)
    (hsn : s < n) :
    ∀ R N, (fun x => Cpre n inpf x0 X j x ∧ x.1 2 = a ∧ x.1 9 = b ∧ x.1 7 = |a - b| ∧ x.1 15 = su) (R, N) →
      Cpre n inpf x0 X j ((runList b_chb0c1 ω tb ⟨1396, R, N⟩).R, (runList b_chb0c1 ω tb ⟨1396, R, N⟩).N) := by
  rintro R N ⟨⟨hfr, h57, h2, h3, hrows⟩, r2, r9, r7, r15⟩
  obtain ⟨g26, g27, g35, g38, g39, g40, g41, g42, g49, g67, g68, g70, g71, g79, g80, g81, rowx, rowj, g14, g28,
    jf, ae, hm, zf, cf⟩ := gf_of n inpf hx0 hfr
  dsimp only at *
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  have hlb : 3 ≤ QB0 n ∧ 4 ≤ T2 n ∧ 64 ≤ INB n ∧ 67 ≤ JB n ∧ 67 ≤ HBS n ∧ 67 ≤ EBS n ∧ 67 ≤ QB n ∧ 68 ≤ AE n ∧ 68 ≤ FLF n ∧ 68 ≤ FL0 n ∧ 68 ≤ ZF n ∧ 68 ≤ HM n ∧ 68 ≤ XB n := by clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega
  have hHB := HBv_eq n inpf
  have hcp := hx0.cfp_lt
  have hcg := hx0.cfp_ge
  have hrj : N (100 + n + s) = JB n + s * n := rowj s hsn
  have hrx : N (100 + s) = XB n + s * Mv n inpf := rowx s hsn
  have hae : R (AE n + s) = |ef n inpf s| := ae s hsn
  have hcf : R (cfp + s) = x0.1 (cfp + s) := cf s hsn
  have hhm : R (HM n + s) = hmv n inpf s := hm s hsn
  simp (config := {maxSteps := 4000000}) (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hs hsn hHB hcp hcg hrj hrx hae hcf hhm; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hs hsn hHB hcp hcg hrj hrx hae hcf hhm; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hs hsn hHB hcp hcg hrj hrx hae hcf hhm ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hs hsn hHB hcp hcg hrj hrx hae hcf hhm hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hs hsn hHB hcp hcg hrj hrx hae hcf hhm hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hs hsn hHB hcp hcg hrj hrx hae hcf hhm hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hs hsn hHB hcp hcg hrj hrx hae hcf hhm ha hk this; omega) | omega) only [b_chb0c1, List.cons_append, List.nil_append,
    runList, stepI, Function.update_self, Function.update_of_ne, h57, h2, h3, g26, g27, g35, g39, g42, g67, g70,
    g71, g79, g80, g81, g14, g28, r2, r9, r7, r15, hs, hrj, hrx, hae, hcf, hhm]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine FrCh.trans n inpf hfr ⟨fun r hr => ?_, fun r hr => ?_⟩
    · unfold chModN at hr; dsimp only; simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hs hsn hHB hcp hcg hrj hrx hae hcf hhm; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hs hsn hHB hcp hcg hrj hrx hae hcf hhm; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hs hsn hHB hcp hcg hrj hrx hae hcf hhm ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hs hsn hHB hcp hcg hrj hrx hae hcf hhm hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hs hsn hHB hcp hcg hrj hrx hae hcf hhm hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hs hsn hHB hcp hcg hrj hrx hae hcf hhm hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hs hsn hHB hcp hcg hrj hrx hae hcf hhm ha hk this; omega) | omega) only [Function.update_of_ne]
    · unfold chModR at hr; dsimp only; simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hs hsn hHB hcp hcg hrj hrx hae hcf hhm; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hs hsn hHB hcp hcg hrj hrx hae hcf hhm; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hs hsn hHB hcp hcg hrj hrx hae hcf hhm ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hs hsn hHB hcp hcg hrj hrx hae hcf hhm hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hs hsn hHB hcp hcg hrj hrx hae hcf hhm hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hs hsn hHB hcp hcg hrj hrx hae hcf hhm hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hs hsn hHB hcp hcg hrj hrx hae hcf hhm ha hk this; omega) | omega) only [Function.update_of_ne]
  all_goals try (dsimp only; simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hs hsn hHB hcp hcg hrj hrx hae hcf hhm; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hs hsn hHB hcp hcg hrj hrx hae hcf hhm; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hs hsn hHB hcp hcg hrj hrx hae hcf hhm ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hs hsn hHB hcp hcg hrj hrx hae hcf hhm hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hs hsn hHB hcp hcg hrj hrx hae hcf hhm hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hs hsn hHB hcp hcg hrj hrx hae hcf hhm hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hs hsn hHB hcp hcg hrj hrx hae hcf hhm ha hk this; omega) | omega) only [Function.update_self, Function.update_of_ne, h57, h2, h3]; done)
  · intro a ha k hk; have := row_lt ha hk; dsimp only; simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hs hsn hHB hcp hcg hrj hrx hae hcf hhm; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hs hsn hHB hcp hcg hrj hrx hae hcf hhm; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hs hsn hHB hcp hcg hrj hrx hae hcf hhm ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hs hsn hHB hcp hcg hrj hrx hae hcf hhm hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hs hsn hHB hcp hcg hrj hrx hae hcf hhm hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hs hsn hHB hcp hcg hrj hrx hae hcf hhm hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hs hsn hHB hcp hcg hrj hrx hae hcf hhm ha hk this; omega) | omega) only [Function.update_of_ne]
    exact hrows a ha k hk
  all_goals try (intro k hk; omega)
  all_goals try (dsimp only; simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hs hsn hHB hcp hcg hrj hrx hae hcf hhm; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hs hsn hHB hcp hcg hrj hrx hae hcf hhm; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hs hsn hHB hcp hcg hrj hrx hae hcf hhm ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hs hsn hHB hcp hcg hrj hrx hae hcf hhm hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hs hsn hHB hcp hcg hrj hrx hae hcf hhm hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hs hsn hHB hcp hcg hrj hrx hae hcf hhm hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hs hsn hHB hcp hcg hrj hrx hae hcf hhm ha hk this; omega) | omega) only [Function.update_self, Function.update_of_ne]; done)

end CH2
end TFIMPhaseDiagram.Classical.M11


