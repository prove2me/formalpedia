-- Prove2me | Definitions.hex_31.hex_9a.Def_TFIMPhaseDiagram_Classical_M11L_CH2b2b2
-- name    : TFIMPhaseDiagram_Classical_M11L_CH2b2b2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T03:41:47.947203+00:00
-- url     : https://prove2.me/theorems/319aeae6-9720-546b-b21c-5242eab0d472
-- title:
--   Theorem 11 program verification, module CH2b2b2
-- statement:
--   Library module `CH2b2b2` of the machine-checked verification of the real-RAM program behind Theorem 11 (computational phase diagram of the transverse-field Ising model): the Proposition 15 cycle sampler, the main program, Hoare-style step-exact specifications of its blocks and loops, the law of the block-Glauber chain it runs, and the probabilistic accuracy analysis. The module consists of definitions and fully proved supporting lemmas; it states no open problems.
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

def FLrestB2 (x0 : Regs) (cfp : ℕ) (X : ℕ → ℕ → ℝ) (s : ℕ) (su : ℝ) (kk : ℕ) (x : Regs) : Prop :=
  x.1 9 = hmv n inpf s ∧ x.1 8 = su * (1 / (Mv n inpf : ℝ)) ∧
    ∀ k < kk, x.1 (HBv n inpf + 4 + 2 * k) = 0 ∧ x.1 (HBv n inpf + 4 + 2 * k + 1) = fld n inpf X s k su

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
lemma spec_c1_restB2 {len cfp : ℕ} {sc : ℝ} {ret : ℕ} {x0 : Regs} (hx0 : ChainPre n inpf len cfp sc ret x0)
    (ω : Tape) (tb j : ℕ) (X : ℕ → ℕ → ℝ) (a b su : ℝ) (s : ℕ) (hs : ⌊(a + b - |a - b|) / 2⌋₊ = s)
    (hsn : s < n) :
    ∀ R N, (fun x => Cpre n inpf x0 X j x ∧ x.1 2 = a ∧ x.1 9 = b ∧ x.1 7 = |a - b| ∧ x.1 15 = su) (R, N) →
      FLrestB2 n inpf x0 cfp X s su 0 ((runList b_chb0c1 ω tb ⟨1396, R, N⟩).R, (runList b_chb0c1 ω tb ⟨1396, R, N⟩).N) := by
  rintro R N ⟨⟨hfr, h57, h2, h3, hrows⟩, r2, r9, r7, r15⟩
  obtain ⟨g26, g27, g35, g38, g39, g40, g41, g42, g49, g67, g68, g70, g71, g79, g80, g81, rowx, rowj, g14, g28,
    jf, ae, hm, zf, cf⟩ := gf_of n inpf hx0 hfr
  dsimp only at *
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  have hHB := HBv_eq n inpf
  have hcp := hx0.cfp_lt
  have hcg := hx0.cfp_ge
  have hrj : N (100 + n + s) = JB n + s * n := rowj s hsn
  have hrx : N (100 + s) = XB n + s * Mv n inpf := rowx s hsn
  have hae : R (AE n + s) = |ef n inpf s| := ae s hsn
  have hcf : R (cfp + s) = x0.1 (cfp + s) := cf s hsn
  have hhm : R (HM n + s) = hmv n inpf s := hm s hsn
  simp (config := {maxSteps := 4000000}) (disch := first | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | omega) only [b_chb0c1, List.cons_append, List.nil_append,
    runList, stepI, Function.update_self, Function.update_of_ne, h57, h2, h3, g26, g27, g35, g39, g42, g67, g70,
    g71, g79, g80, g81, g14, g28, r2, r9, r7, r15, hs, hrj, hrx, hae, hcf, hhm]
  unfold FLrestB2
  refine ⟨?_, ?_, ?_⟩
  all_goals try (dsimp only; simp (disch := first | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | omega) only [Function.update_self, Function.update_of_ne, h57, h2, h3]; done)
  all_goals try (intro k hk; omega)
  all_goals try (dsimp only; simp (disch := first | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hi; omega) | omega) only [Function.update_self, Function.update_of_ne]; done)

end CH2
end TFIMPhaseDiagram.Classical.M11


