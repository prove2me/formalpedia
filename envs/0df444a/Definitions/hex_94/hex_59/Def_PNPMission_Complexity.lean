-- Prove2me | Definitions.hex_94.hex_59.Def_PNPMission_Complexity
-- name    : PNPMission_Complexity
-- status  : Definition
-- author  : @Frank Vega
-- created : 2026-11-30T21:21:58.368382+00:00
-- url     : https://prove2.me/theorems/94593bcd-267c-51df-a7ee-92c9d1a4794b
-- title:
--   Polynomial-time computation, the classes $\mathrm{P}$ and $\mathrm{NP}$, and $\mathrm{P}=\mathrm{NP}$
-- statement:
--   Languages are sets of bit strings (`List Bool`). A function on bit strings is **polynomial-time computable** when Mathlib's multi-stack Turing machine model `Turing.TM2ComputableInPolyTime` computes it, with the identity encoding on bit strings (alphabet $\{0,1\}$) and, for decision functions, the one-symbol encoding of a bit.
--
--   A language $L$ is in $\mathrm{P}$ when its characteristic function is polynomial-time computable. It is in $\mathrm{NP}$ when there are a language $V\in\mathrm{P}$ and a polynomial $p$ with coefficients in $\mathbb N$ such that
--   $$x\in L\iff \exists w\in\{0,1\}^*,\ |w|\le p(|x|)\ \wedge\ \langle x,w\rangle\in V,$$
--   where the pair $\langle x,w\rangle$ writes each bit $b$ of $x$ as the two bits $1,b$, then a separator $0$, then $w$. The statement $\mathrm{P}=\mathrm{NP}$ says that a language is in $\mathrm{NP}$ if and only if it is in $\mathrm{P}$.
-- source:
--   Standard definitions of P and NP (used in the conditional consequence of the paper) — https://github.com/frankvegadelgado/pnp/blob/p-versus-np/doc/paper.tex; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

import Mathlib

namespace PNPMission

/-- Encoding of bit strings over the alphabet `Bool` (the identity encoding). -/
def bitStringEncoding : List Bool → List Bool := id

/-- Encoding of a single bit as a one-symbol string. -/
def boolEncoding : Bool → List Bool := fun b => [b]

/-- A function on bit strings is computable in polynomial time by a multi-stack Turing machine
(Mathlib's `Turing.TM2ComputableInPolyTime`, with the identity encoding on bit strings). -/
def PolyTimeComputable (f : List Bool → List Bool) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime bitStringEncoding bitStringEncoding f)

/-- A language `L` of bit strings is in `P`: its characteristic function is computable in
polynomial time. -/
def InP (L : Set (List Bool)) : Prop :=
  ∃ f : List Bool → Bool, (∀ x, f x = true ↔ x ∈ L) ∧
    Nonempty (Turing.TM2ComputableInPolyTime bitStringEncoding boolEncoding f)

/-- Pairing of an input `x` with a witness `w` as one bit string: every bit `b` of `x` is written
as `true, b`, then comes the separator `false`, then `w`. -/
def pairBits (x w : List Bool) : List Bool :=
  x.flatMap (fun b => [true, b]) ++ [false] ++ w

/-- A language `L` is in `NP`: there are a verifier language `V ∈ P` and a polynomial `p` such that
`x ∈ L` exactly when some witness `w` of length at most `p(|x|)` has `pairBits x w ∈ V`. -/
def InNP (L : Set (List Bool)) : Prop :=
  ∃ (V : Set (List Bool)) (p : Polynomial ℕ), InP V ∧
    ∀ x : List Bool, x ∈ L ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ pairBits x w ∈ V

/-- `P = NP`, as an equality of classes of languages of bit strings. -/
def PEqNP : Prop := ∀ L : Set (List Bool), InNP L ↔ InP L

end PNPMission


