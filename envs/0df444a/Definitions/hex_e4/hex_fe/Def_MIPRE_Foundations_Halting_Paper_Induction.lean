-- Prove2me | Definitions.hex_e4.hex_fe.Def_MIPRE_Foundations_Halting_Paper_Induction
-- name    : MIPRE_Foundations_Halting_Paper_Induction
-- status  : Definition
-- author  : @thomasvidick
-- created : 2026-10-15T19:13:27.081386+00:00
-- url     : https://prove2.me/theorems/e4fed09b-d0f6-49b6-96e9-fea04b7cdb02
-- title:
--   The two classes along the levels $C, 2^C, 2^{2^C}, \dots$ of the paper's recursion
-- statement:
--   Blueprint `thm:halting` in the paper's form is proved in `Paper/Induction.lean` at a fixed level, from the decider of `Paper/Decider.lean` and gap-preserving compression: if $M$ halts on the empty input, $\mathcal{V}^{\mathrm{halt}}$ has a value-$1$ PCC strategy at level $C$, and otherwise $\mathrm{val}^*(\mathcal{V}^{\mathrm{halt}}_C) \le 1/2$. This bundle defines the level, the levels of the recursion, the compressed verifier, the two branch events and the two classes the induction runs on. Fix $G$, $U$, $UT$ and $S'$.
--
--   `MIPRE.Halting.C G = max G.C₀ 2` is the level the reduction outputs, so that the time clauses of `IsBounded` apply there; `lv G : ℕ → ℕ` are the levels of the recursion started at $C$, `lv G 0 = C G` and `lv G (j + 1) = 2 ^ lv G j`. `W G U UT S' M lam` is the compressed verifier of $\mathcal{V}^{\mathrm{halt}}$, `G.output ((Vhalt …).sampler.prog, (Vhalt …).decider.prog) lam`, the same at every level. `branch1 M n` says that the first branch fires, `(evalWithin M nil (Nat.size n)).isSome = true`: $M$ halts on the empty input within $\mathrm{size}\,n$; `branch2 G U UT S' M lam n` says that the second fires: the search `searchP S' lam (dec …)` halts on the empty input within $\mathrm{size}\,n$. The classes at level $n$ are
--   $$A\;n \;:\Leftrightarrow\; (\mathrm{Vhalt}\;M\;\lambda).\mathrm{HasPerfectPCC}\;n\;(n^\lambda), \qquad B\;n \;:\Leftrightarrow\; (\mathrm{Vhalt}\;M\;\lambda).\mathrm{valStar}\;n\;(n^\lambda) \le 1/2,$$
--   a value-$1$ PCC strategy, respectively value at most $1/2$, with answers of length at most $n^\lambda$. The two embedded lemmas are the `@[simp]` equations `lv_zero` and `lv_succ`.
--
--   The argument of the module (theorems not part of this bundle) is the compressibility criterion's at the fixed level $C$: `GapCompression.completeness` and `soundness` carry $A(2^n) \to A(n)$ and $B(2^n) \to B(n)$ where neither branch fires (blueprint `lem:dhalt-values`), branch 1 puts a level in $A$ and branch 2 in $B$, and the search halts exactly when the start level has value above $1/2$.
--
--   **Formalization Note**. `A` and `B` are `Prop`-valued functions of $S'$, $M$, $\lambda$ and $n$, not sets of strings as `classA` and `classB` of the criterion route are; their answer bound is $n^\lambda$, while the final statement cuts answers at `G.bound (C + λ)`. `W` is a `noncomputable abbrev`; `branch1` and `branch2` are stated through the `noncomputable` `evalWithin`, as the equation `= true` on the `Bool` `isSome`. `C` and `lv` take only `G`.
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Foundations/Halting/Paper/Induction.lean

/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Foundations/Halting/Paper/Induction.lean (definition bundle: declarations the uploaded statements rest on);
   produced mechanically by prove2me/tools/gen.py, never edited by hand. -/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Computability.Halting
import Mathlib.Computability.Partrec
import Mathlib.Computability.PartrecBasis
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.RE
import Mathlib.Computability.TuringMachine.Config
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Logic.Denumerable
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_32.hex_a9.Def_MIPRE_Foundations_CL_Register
import Definitions.hex_c8.hex_b3.Def_MIPRE_Foundations_CL_Basic
import Definitions.hex_c9.hex_2f.Def_MIPRE_Foundations_CL_Closure
import Definitions.hex_07.hex_8f.Def_MIPRE_Foundations_Cost_Basic
import Definitions.hex_30.hex_5e.Def_MIPRE_Foundations_Cost_Basic_B
import Definitions.hex_3c.hex_5c.Def_MIPRE_Foundations_Cost_Encoding
import Definitions.hex_90.hex_3c.Def_MIPRE_Foundations_Cost_Encoding_B
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
import Definitions.hex_58.hex_e3.Def_MIPRE_Foundations_CL_Sampler
import Definitions.hex_bd.hex_92.Def_MIPRE_Foundations_ValueApprox_RawInt
import Definitions.hex_28.hex_94.Def_MIPRE_Foundations_Games
import Definitions.hex_11.hex_6e.Def_MIPRE_Foundations_ValueApprox
import Definitions.hex_f3.hex_eb.Def_MIPRE_Foundations_ValueApprox_Cayley
import Definitions.hex_8e.hex_81.Def_MIPRE_Foundations_ValueApprox_Projective
import Definitions.hex_42.hex_a2.Def_MIPRE_Foundations_ValueApprox_Gaussian
import Definitions.hex_db.hex_b0.Def_MIPRE_Foundations_ValueApprox_Norms
import Definitions.hex_a5.hex_27.Def_MIPRE_Foundations_ValueApprox_Dense
import Definitions.hex_2c.hex_96.Def_MIPRE_Foundations_ValueApprox_Strategy
import Definitions.hex_17.hex_e9.Def_MIPRE_Foundations_GameTransport
import Definitions.hex_e1.hex_3c.Def_MIPRE_HaltingGameValue
import Definitions.hex_a8.hex_f0.Def_MIPRE_Foundations_GameDescription
import Definitions.hex_6e.hex_c5.Def_MIPRE_Foundations_ValueApprox_RawStrategy
import Definitions.hex_52.hex_ca.Def_MIPRE_Foundations_ValueApprox_RawSemantics
import Definitions.hex_d9.hex_4b.Def_MIPRE_Foundations_ValueApprox_RawComplete
import Definitions.hex_6e.hex_e8.Def_MIPRE_Foundations_ValueApprox_RawPrimrec
import Definitions.hex_92.hex_c4.Def_MIPRE_Foundations_ValueApprox_RE
import Definitions.hex_cf.hex_16.Def_MIPRE_Foundations_Cost_Closure
import Definitions.hex_de.hex_62.Def_MIPRE_Foundations_Cost_Toolkit
import Definitions.hex_e2.hex_30.Def_MIPRE_Foundations_Cost_Toolkit_B
import Definitions.hex_4c.hex_18.Def_MIPRE_Foundations_Cost_Machine
import Definitions.hex_6c.hex_63.Def_MIPRE_Foundations_Cost_Machine_B
import Definitions.hex_c8.hex_6e.Def_MIPRE_Foundations_Cost_Loops
import Definitions.hex_f4.hex_e2.Def_MIPRE_Foundations_Cost_Loops_B
import Definitions.hex_b8.hex_3f.Def_MIPRE_Foundations_Cost_Codable
import Definitions.hex_c0.hex_90.Def_MIPRE_Foundations_Cost_Codable_B
import Definitions.hex_92.hex_62.Def_MIPRE_Foundations_Cost_MachineData
import Definitions.hex_54.hex_96.Def_MIPRE_Foundations_Cost_MachineData_B
import Definitions.hex_e3.hex_d4.Def_MIPRE_Foundations_Cost_Interpreter
import Definitions.hex_19.hex_05.Def_MIPRE_Foundations_Cost_Interpreter_B
import Definitions.hex_6d.hex_a3.Def_MIPRE_Foundations_Cost_Unary
import Definitions.hex_34.hex_54.Def_MIPRE_Foundations_Cost_MachineBound
import Definitions.hex_2a.hex_fd.Def_MIPRE_Foundations_Cost_MachineBound_B
import Definitions.hex_b6.hex_7e.Def_MIPRE_Foundations_Cost_Universal
import Definitions.hex_65.hex_89.Def_MIPRE_Foundations_Cost_Universal_B
import Definitions.hex_a9.hex_d0.Def_MIPRE_Foundations_Cost_Kleene
import Definitions.hex_03.hex_d1.Def_MIPRE_Foundations_Cost_Kleene_B
import Definitions.hex_12.hex_52.Def_MIPRE_Foundations_Cost_FromPartrec
import Definitions.hex_4a.hex_af.Def_MIPRE_Foundations_Cost_FromPartrec_B
import Definitions.hex_e9.hex_c9.Def_MIPRE_Foundations_Cost_Partrec
import Definitions.hex_46.hex_3e.Def_MIPRE_Foundations_Cost_Partrec_B
import Definitions.hex_f6.hex_12.Def_MIPRE_Foundations_Cost_Semidecide
import Definitions.hex_8d.hex_7c.Def_MIPRE_Foundations_ClassMIPStarComputable
import Definitions.hex_b8.hex_1a.Def_MIPRE_Foundations_GameDouble
import Definitions.hex_1f.hex_25.Def_MIPRE_Foundations_Verifier
import Definitions.hex_20.hex_08.Def_MIPRE_Foundations_GapCompression
import Definitions.hex_2d.hex_c8.Def_MIPRE_Foundations_VerifierValue
import Definitions.hex_74.hex_ed.Def_MIPRE_Foundations_Halting_Freeze
import Definitions.hex_ac.hex_3b.Def_MIPRE_Foundations_Halting_Classes
import Definitions.hex_ed.hex_3c.Def_MIPRE_Foundations_Halting_Descriptions
import Definitions.hex_87.hex_02.Def_MIPRE_Foundations_Cost_Numeric
import Definitions.hex_c1.hex_87.Def_MIPRE_Foundations_Cost_Numeric_B
import Definitions.hex_7c.hex_54.Def_MIPRE_Foundations_Halting_Lists
import Definitions.hex_0f.hex_bc.Def_MIPRE_Foundations_Cost_Growth
import Definitions.hex_a1.hex_f9.Def_MIPRE_Foundations_Halting_Arith
import Definitions.hex_72.hex_40.Def_MIPRE_Foundations_Halting_Wrapper
import Definitions.hex_99.hex_d6.Def_MIPRE_Foundations_Halting_Enumerate
import Definitions.hex_84.hex_6c.Def_MIPRE_Foundations_Cost_BoundedEval
import Definitions.hex_d2.hex_ed.Def_MIPRE_Foundations_Halting_Tabulate
import Definitions.hex_26.hex_5a.Def_MIPRE_Foundations_Cost_BitQuery
import Definitions.hex_bb.hex_f0.Def_MIPRE_Foundations_Cost_Succinct
import Definitions.hex_3a.hex_08.Def_MIPRE_Foundations_Cost_Clocked
import Definitions.hex_f8.hex_90.Def_MIPRE_Foundations_Cost_Threshold
import Definitions.hex_c5.hex_03.Def_MIPRE_Foundations_Compression
import Definitions.hex_a4.hex_df.Def_MIPRE_Foundations_Cost_Fold
import Definitions.hex_c1.hex_5a.Def_MIPRE_Foundations_Cost_Binary
import Definitions.hex_58.hex_0b.Def_MIPRE_Foundations_Cost_ManyOne
import Definitions.hex_2a.hex_a3.Def_MIPRE_Foundations_Halting_PolyBounded
import Definitions.hex_ce.hex_78.Def_MIPRE_Foundations_Halting_CostBudget
import Definitions.hex_b6.hex_03.Def_MIPRE_Foundations_Halting_Instantiation
import Definitions.hex_80.hex_33.Def_MIPRE_Foundations_Halting_Serial
import Definitions.hex_13.hex_e8.Def_MIPRE_Foundations_Halting_Semidecider
import Definitions.hex_33.hex_7c.Def_MIPRE_Foundations_Halting_WrapperCost
import Definitions.hex_e5.hex_2b.Def_MIPRE_Foundations_Halting_Strings
import Definitions.hex_f8.hex_66.Def_MIPRE_Foundations_Halting_Reduction
import Definitions.hex_eb.hex_2d.Def_MIPRE_Foundations_Halting_Compressor
import Definitions.hex_54.hex_aa.Def_MIPRE_Foundations_Halting_Paper_TabulateL
import Definitions.hex_99.hex_e9.Def_MIPRE_Foundations_Halting_Paper_Decider

/-!
# The halting verifier along the paper's route: the values at level `C`

Blueprint `thm:halting` in the paper's form, at a fixed level, from the decider of
`Paper/Decider.lean` and gap-preserving compression: for a machine `M` and a parameter `λ`
such that `𝒱^halt_{M,λ}` is `λ`-bounded (the accounting of `Paper/Cost.lean` supplies one),

* if `M` halts on the empty input, `𝒱^halt` has a value-`1` PCC strategy at level `C`;
* if it does not, `val*(𝒱^halt_C) ≤ 1/2`;

with `C = max C₀ 2` and answers of length at most `G.bound (C + λ)`.

The argument is the criterion's (`Cost.compressibility_criterion_levels`) at the fixed level
`C`, along the levels `C, 2 ^ C, 2 ^ (2 ^ C), …` of the recursion (`lv`): the two classes are
`A n`, a value-`1` PCC strategy at level `n` with answers of length at most `n ^ λ`, and `B n`,
value at most `1/2` there; `GapCompression.completeness` and `soundness` carry `A (2 ^ n) → A n`
and `B (2 ^ n) → B n` at every level where neither of the decider's first two branches fires
(`lem:dhalt-values`, the acceptance agreement with the compressed verifier); branch 1 puts a
level in `A` outright and branch 2 in `B`; and the search halts exactly when the start level
has value above `1/2` (`exists_semL`, `tabL_value`), which is what rules the search out below
the level where `M` halts, and rules the start level out of `B`'s complement when `M` does not.
-/

namespace MIPRE.Halting

open Cost Cost.Prog

variable (G : GapCompression) (U : UniversalMachine) (UT : ClockedUniversalMachine)

/-- The level the reduction outputs: `max C₀ 2`, so that the time clauses of `IsBounded` apply
there. -/
def C (G : GapCompression) : ℕ := max G.C₀ 2

/-- The levels of the recursion started at `C`: `C, 2 ^ C, 2 ^ (2 ^ C), …`. -/
def lv (G : GapCompression) : ℕ → ℕ
  | 0 => C G
  | j + 1 => 2 ^ lv G j

@[simp] theorem lv_zero : lv G 0 = C G := rfl

@[simp] theorem lv_succ (j : ℕ) : lv G (j + 1) = 2 ^ lv G j := rfl

section

variable {S' : Prog} (hS' : S'.WellScoped 1)
  (hsem : ∀ x : BitStr, Halts S' (encode x) ↔
    (1 : ℝ) / 2 < quantumValue (tabL G U x (C G)).game)
  (M : Prog) (lam : ℕ)
  (hb : (Vhalt G U UT S' M lam).IsBounded lam)
  (hpoly : ∀ n, 2 ≤ n → G.bound.eval (n + lam) ≤ n ^ lam)

include hS' hsem hb hpoly

/-- The compressed verifier of `𝒱^halt`, the same at every level. -/
noncomputable abbrev W (S' M : Prog) (lam : ℕ) : Verifier 7 :=
  G.output ((Vhalt G U UT S' M lam).sampler.prog, (Vhalt G U UT S' M lam).decider.prog) lam

/-- The first branch fires: `M` halts within `Nat.size n`. -/
def branch1 (M : Prog) (n : ℕ) : Prop := (evalWithin M .nil (Nat.size n)).isSome = true

/-- The second branch fires: the search halts within `Nat.size n`. -/
def branch2 (S' M : Prog) (lam n : ℕ) : Prop :=
  (evalWithin (searchP S' lam (dec G U UT S' M lam)) .nil (Nat.size n)).isSome = true

/-! ## The acceptance of `𝒱^halt` at a level, by branch -/

/-! ## The two classes and the compression steps -/

/-- The class `A` at level `n`: a value-`1` PCC strategy with answers of length at most `n ^ λ`. -/
def A (S' M : Prog) (lam n : ℕ) : Prop := (Vhalt G U UT S' M lam).HasPerfectPCC n (n ^ lam)

/-- The class `B` at level `n`: value at most `1/2` with answers of length at most `n ^ λ`. -/
def B (S' M : Prog) (lam n : ℕ) : Prop := (Vhalt G U UT S' M lam).valStar n (n ^ lam) ≤ 1 / 2

/-! ## The search and the start level -/

/-! ## The two cases -/

end

end MIPRE.Halting


