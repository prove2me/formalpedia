-- Prove2me | Definitions.hex_09.hex_48.Def_CTT_Turing
-- name    : CTT_Turing
-- status  : Definition
-- author  : @LG
-- created : 2026-12-06T16:37:13.46989+00:00
-- url     : https://prove2.me/theorems/09482eef-f161-5337-8c98-0db145cdb30d
-- title:
--   Turing computability of partial functions $\mathbb{N} \rightharpoonup \mathbb{N}$ on TM2 machines
-- statement:
--   The partial-function Turing-computability predicate that Mathlib lacks (its `Turing.TM2Computable` covers only total functions), built honestly on Mathlib's bundled TM2 machines:
--
--   1. `CTT.encN : ℕ → List Bool` is the fixed tape encoding of a natural number: $n$ is represented by $n$ copies of `true` (unary).
--   2. `CTT.TuringMachineWithNatIO` bundles a `Turing.FinTM2` machine with fixed identifications of its input and output stack alphabets with `Bool` (two equivs), so tapes carry encodings of numbers.
--   3. `CTT.TuringComputableOn f M` says, for the partial function $f : \mathbb{N} \rightharpoonup \mathbb{N}$ and machine $M$: whenever $f(n) = m$, $M$ run on the encoding of $n$ halts with the encoding of $m$ on its output stack (`Turing.TM2Outputs`, existence-wrapped since Mathlib's `EvalsTo` carries step data and lives in `Type`); and whenever $f(n)$ is undefined ($\lnot (f\,n).\mathrm{Dom}$), $M$ diverges on the encoding of $n$ — the target `none` of `TM2Outputs` records non-halting. Divergence is thus required exactly where the function is undefined: "no output" is never confused with any particular output.
--   4. `CTT.TuringComputable f` says some machine computes $f$ in this sense.
--
--   **Formalization Note.** The encoding is fixed once and for all (unary), making the predicate a definite proposition about concrete machines; the choice of encoding is immaterial for everything stated in this mission.
-- source:
--   A. M. Turing, "On computable numbers, with an application to the Entscheidungsproblem", Proceedings of the London Mathematical Society s2-42 (1936), 230-265, https://doi.org/10.1112/plms/s2-42.1.230. — the machine model; Mathlib Community, Mathlib/Computability (Nat.Partrec, PartrecToTM2.tr_eval, Turing.FinTM2, TM2Outputs), https://github.com/leanprover-community/mathlib4/tree/master/Mathlib/Computability. — the TM2 formalism the predicate is built on.

import Mathlib

/-!
# Turing computability for partial functions on the natural numbers

Mathlib's `Turing.TM2Computable` expresses computability of *total* functions
`α → β` by Turing machines (TM2). The Church-Turing thesis, however, is a
statement about *partial* functions: a computation may fail to halt, and
failure to halt must not be conflated with any particular output. This file
defines `CTT.TuringComputable (f : ℕ →. ℕ)`, a Turing-computability predicate
for partial functions built directly on Mathlib's bundled TM2 machines
(`Turing.FinTM2`, `Turing.TM2Outputs`).

The definition is honest about partiality in both directions:

* if `f n = some m`, the machine must halt on the encoding of `n` with the
  encoding of `m` on its output stack;
* if `f n = none`, the machine must diverge on the encoding of `n`
  (`Turing.TM2Outputs M.tm input none` records non-halting).

Numbers are encoded in unary (`List.replicate n true`) on a Boolean input
stack; the choice of encoding is fixed once and for all so that the predicate
is a definite proposition about concrete machines.
-/

namespace CTT

/-- The standard tape encoding of a natural number used throughout:
`n` is represented by `n` copies of `true`. -/
def encN : ℕ → List Bool := fun n => List.replicate n true

/-- A bundled TM2 machine equipped with a fixed way of representing natural
numbers as Boolean tapes on its input and output stacks. -/
structure TuringMachineWithNatIO where
  /-- the underlying bundled TM2 machine -/
  tm : Turing.FinTM2
  /-- identification of the input stack alphabet with `Bool` -/
  inputAlphabet : tm.Γ tm.k₀ ≃ Bool
  /-- identification of the output stack alphabet with `Bool` -/
  outputAlphabet : tm.Γ tm.k₁ ≃ Bool

/-- `TuringComputableOn f M` says that the machine `M`, run on the unary
encoding of `n`, halts with the unary encoding of `m` whenever `f n` is
defined with value `m`, and diverges whenever `f n` is undefined. -/
def TuringComputableOn (f : ℕ →. ℕ) (M : TuringMachineWithNatIO) : Prop :=
  ∀ n : ℕ, ∀ m : ℕ,
    (f n = some m →
      Nonempty (Turing.TM2Outputs M.tm (M.inputAlphabet.invFun <$> encN n)
        (some (M.outputAlphabet.invFun <$> encN m)))) ∧
    (¬(f n).Dom →
      Nonempty (Turing.TM2Outputs M.tm (M.inputAlphabet.invFun <$> encN n) none))

/-- `TuringComputable f` says that the partial function `f : ℕ →. ℕ` is
computed by some TM2 machine in the above sense. -/
def TuringComputable (f : ℕ →. ℕ) : Prop :=
  ∃ M : TuringMachineWithNatIO, TuringComputableOn f M

end CTT


