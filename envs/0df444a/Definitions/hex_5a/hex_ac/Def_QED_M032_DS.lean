-- Prove2me | Definitions.hex_5a.hex_ac.Def_QED_M032_DS
-- name    : QED_M032_DS
-- status  : Definition
-- author  : @nirsi_math
-- created : 2026-12-01T23:03:13.391604+00:00
-- url     : https://prove2.me/theorems/5aaceedf-dbad-5a1d-ada9-f3cff0f57983
-- title:
--   QED-M032: data-structure form of the thin-product matrix theorem
-- statement:
--   Data-structure form of the thin-product matrix theorem behind QED-M032.
--
--   `ThinQuery ε K` is the online version of the thin-product problem of `Definitions.Def_QED_M032`: the first phase receives the full encoding of an instance (the two integer matrices `X ∈ ℤ^{N×D}`, `Y ∈ ℤ^{D×N}` and the list of requested index pairs), and each later phase receives one requested pair `[i, j]`; the output of that phase is the requested entry `(XY)_{ij}`, zig-zag encoded. The output of the preprocessing phase is unconstrained.
--
--   `MemSafe prog w B` says that the program never writes a memory cell at address `≥ B`, from any configuration. A program can enforce this by masking its store addresses, and every data structure that keeps its state in the first `O(input length)` cells satisfies it.
--
--   `ThinQueryDS ε γp γq` is the data-structure form of the matrix theorem: some deterministic word-RAM algorithm with word-size constant `wc ≥ 4` preprocesses any instance in `O(N²/D^{γp})` steps and answers all `|W|` requested-entry queries in total time `O(|W| · D^{γq})`, with `γp > 0`, `0 < γq < 1/2`, uniformly in the entry-size exponent `K`, and using only `O(input length)` memory.
--
--   This is the interface used by Majdoddin, *Thin matrix products up to D ≤ N^0.172 and lossless reductions for 3SUM, Exact Triangle and APSP* (arXiv:2610.17420), Theorems 24 and 25: the data-structure form is proved first, and the prescribed-entries form follows by running one query per wanted entry and using `|W| · D^{γq} ≤ N²/D^{1/2-γq}`.
-- source:
--   Majdoddin, Thin matrix products up to D <= N^0.172 and lossless reductions for 3SUM, Exact Triangle and APSP, arXiv:2610.17420, Theorem 24 (data structure) and Theorem 25 (prescribed entries); QED-M032, https://floration.github.io/QED/#QED-M032

import Mathlib
import Definitions.hex_b3.hex_43.Def_QED_M032

/-!
# QED-M032: data-structure form of the thin-product matrix theorem

The QED-M032 target asks whether some `ε > ln 4 / (5 * ln 5)` is *good*, i.e. whether
requested entries of an `N × D` by `D × N` integer product can be computed in
`O(N²/D^γ)` time for `D ≤ N^ε`.  The published matrix theorem is proved in two steps
(Majdoddin, arXiv:2610.17420, Theorems 24 and 25): first a *data structure* that
preprocesses the two matrices and then answers single-entry queries, and then the
prescribed-entries form by running one query per wanted entry, using
`|W| · D^q ≤ N²/D^(1/2-q)`.

This file states the data-structure form in the shared QED word-RAM model
(`WROnlineProblem` / `WROnlineSolvesIn` from `Definitions.Def_QED_M032`), together with
the memory-safety condition that makes the passage back to the batch model a purely
combinatorial simulation.
-/

namespace OpenProblems.QEDM032

noncomputable section

/-- The online (data-structure) version of the thin-product problem.  The first phase
receives the full encoding of an instance (both matrices and the requested pairs); each
later phase receives one requested index pair `[i, j]`.  The output of the phase for
`[i, j]` is the requested entry `(XY)_{ij}`, zig-zag encoded.  The output of the
preprocessing phase is unconstrained. -/
def ThinQuery (ε : ℝ) (K : ℕ) : WROnlineProblem where
  Inst := ThinInst ε K
  phases := fun x => x.enc :: x.pairs.map (fun p => [p.1, p.2])
  Correct := fun x outs => outs.drop 1 = x.pairs.map (fun p => [wrInt (x.prod p.1 p.2)])

/-- Memory safety: from *any* configuration, the program never writes a memory cell at
address `≥ B`.  A program can enforce this itself by masking store addresses, and every
data structure that stores its state in the first `O(input length)` cells satisfies it. -/
def MemSafe (prog : List WRInstr) (w B : ℕ) : Prop :=
  ∀ (s : WRCfg) (t a : ℕ), B ≤ a →
    ((wrStep prog w (fun _ => 0))^[t] s).mem a = s.mem a

/-- `ThinQueryDS ε γp γq` is the data-structure form of the thin-product matrix theorem:
some deterministic word-RAM data structure preprocesses an instance in
`O(N²/D^γp)` steps and answers all `|W|` entry queries in total time
`O(|W| · D^γq)`, with `γq < 1/2`, for every entry-size exponent `K`, and using only
`O(input length)` memory. -/
def ThinQueryDS (ε γp γq : ℝ) : Prop :=
  0 < γp ∧ 0 < γq ∧ γq < 1 / 2 ∧
    ∀ K : ℕ, ∃ A : WRAlgo, ∃ C : ℝ, 4 ≤ A.wc ∧
      (∀ x : ThinInst ε K, ∀ w : ℕ,
        WROK A.wc (wrAllWords ((ThinQuery ε K).phases x)) w →
        MemSafe A.prog w (4 * x.enc.length + 100)) ∧
      ∀ x : ThinInst ε K, ∀ w : ℕ,
        WROK A.wc (wrAllWords ((ThinQuery ε K).phases x)) w →
        ∃ ts : List ℕ, ∃ outs : List (List ℕ),
          wrPhases A.prog w (fun _ => 0) (wrInit w []) ((ThinQuery ε K).phases x) ts outs ∧
          (ts.take 1).sum ≤ wrBudget C ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γp) ∧
          (ts.drop 1).sum ≤ wrBudget C ((x.pairs.length : ℝ) * (x.D : ℝ) ^ γq) ∧
          (ThinQuery ε K).Correct x outs

end

end OpenProblems.QEDM032


