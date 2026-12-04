-- Prove2me | Definitions.hex_25.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_N0LeNs
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_N0LeNs
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T15:55:32.509345+00:00
-- url     : https://prove2.me/theorems/25ddcc5e-13ee-5cfd-ad1d-684a03f51497
-- title:
--   N0 Le Ns
-- statement:
--   Definitions and structural lemmas for N0 Le Ns, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/N0LeNs.lean

import Mathlib
import Definitions.hex_2d.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PageOKRun
import Definitions.hex_1c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_XLeOfSqLeFMulR
import Theorems.hex_50.hex_c8.Thm_Formalism_BasicNotions_ParamsT_nW_even
import Theorems.hex_42.hex_5c.Thm_P2M_Formalism_BasicNotions_ParamsT_even_nP__d16dd7786498

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.RunJoin.InhAll
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.MainNotions.Gaps.EtaleWeightGaps.Num GlobalTheory.RunJoin GlobalTheory.RunJoin.Inh
open GlobalTheory.Survey.NumericBoundConstants
def prog (p l g : ℕ) (i : Fin p) : ℕ := l + (p - 1 - i.1) * g
theorem prog_anti (p l g : ℕ) : Antitone (prog p l g) := by
  intro i k hik
  have h : i.1 ≤ k.1 := hik
  show l + (p - 1 - k.1) * g ≤ l + (p - 1 - i.1) * g
  have : p - 1 - k.1 ≤ p - 1 - i.1 := by omega
  exact Nat.add_le_add_left (Nat.mul_le_mul_right g this) l
def twoW (D : D7) (j l l' g n : ℕ) (hn : Even n) : WeightFamilies.Wt D j where
  aP _ := prog _ l g
  aM _ := prog _ l' g
  aPlus_antitone _ := prog_anti _ _ _
  aM_anti _ := prog_anti _ _ _
  n := n
  n_even := hn
variable {D : D7} {j : ℕ}
def mu (D : D7) (j : ℕ) : ℝ := ((max (D.R.sigW j).2 1 : ℕ) : ℝ)
section Run
variable (X : RunN D) (j)
def ka : WeightFamilies.Wt D j := twoW D j X.kl (X.Tq * X.Q0) (X.Tq * X.Q - 2) D.R.nV X.nV_even
def wL : WeightFamilies.Wt D j := twoW D j X.Q0 X.Q0 X.Q X.nW X.nW_even
def wF : WeightFamilies.Wt D j :=
  twoW D j ((Dm D + 2) * X.nW + 2 * D.R.r + (Dm D + 2) * X.Q0) ((Dm D + 2) * X.Q0) ((Dm D + 2) * X.Q - 2) X.nP X.even_nP₂
variable {j}
end Run
variable {L : SizeData₂ D} {P : ParameterChoice' D L}
section Record
variable (T : ParamsT D L P) (S : SizesAt L) (hZ : 10 ^ 60 ≤ zBase L) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m)
include h1 h2
end Record
end GlobalTheory.RunJoin.InhAll


