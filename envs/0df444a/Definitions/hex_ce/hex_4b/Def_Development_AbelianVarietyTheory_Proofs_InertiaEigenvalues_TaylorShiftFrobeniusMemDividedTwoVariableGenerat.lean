-- Prove2me | Definitions.hex_ce.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TaylorShiftFrobeniusMemDividedTwoVariableGenerat
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TaylorShiftFrobeniusMemDividedTwoVariableGenerat
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T11:17:11.16865+00:00
-- url     : https://prove2.me/theorems/ce4b47ed-fe5d-5559-8181-572996e4e98a
-- title:
--   Taylor Shift Frobenius Mem Divided Two Variable Generat
-- statement:
--   Definitions and structural lemmas for Taylor Shift Frobenius Mem Divided Two Variable Generat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TaylorShiftFrobeniusMemDividedTwoVariableGenerat.lean

import Definitions.hex_be.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NatCastNeZeroPs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter GlobalTheory.CrysPrism
open scoped Formalism.Per
noncomputable section
namespace GlobalTheory.CrysPrism.ShMem
section Main
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} [NeZero a]
def nSh (e : ℕ) (p : ℕ × ℕ) : ℕ := (p.2 / e).factorial * (p.2 + p.1).descFactorial p.1
variable (l a) in

def wSh (e : ℕ) (x : (Wq l a)⟦X⟧) (p : ℕ × ℕ) : Wq l a :=
  (nSh e p : Wq l a) * coeff (p.2 + p.1) (frobS l a x)
def wDiff (e : ℕ) (x : (Wq l a)⟦X⟧) (p : ℕ × ℕ) : Wq l a :=
  if p.1 ≠ 0 ∧ l ∣ nSh e p then ((nSh e p / l : ℕ) : Wq l a) * coeff (p.2 + p.1) (frobS l a x) else 0
end Main
end GlobalTheory.CrysPrism.ShMem


