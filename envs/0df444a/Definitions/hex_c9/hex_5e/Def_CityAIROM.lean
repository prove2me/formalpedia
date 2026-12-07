-- Prove2me | Definitions.hex_c9.hex_5e.Def_CityAIROM
-- name    : CityAIROM
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-07T21:52:46.054147+00:00
-- url     : https://prove2.me/theorems/c95e252f-1d71-58ec-92e6-c6deaacd8d8e
-- title:
--   Random oracles with auxiliary input: oracle query trees, bit-fixing oracles, one-wayness and salted collision games
-- statement:
--   Model for the auxiliary-input random-oracle model (AI-ROM) and the bit-fixing random-oracle model (BF-ROM). The random oracle is a uniformly random function $H:X\to Y$ between finite types; probabilities are finite uniform averages (`prob`). Online algorithms are deterministic adaptive query trees `OComp Q R α` (`eval` runs one against a function oracle, `queries` lists its queries, `QueryBounded c T` says it makes at most $T$ queries for every oracle). A partial assignment $f:X\to Y\cup\{\bot\}$ fixes `fixedCard f` points; `Consistent f H` says $H$ agrees with $f$; `probBF f E` is the probability of $E(H,\omega)$ when $H$ is uniform among the functions consistent with $f$ and $\omega$ is uniform; `probOn B E` is the same with $H$ uniform on a finite set $B$. `owGame B x` is the one-wayness game (challenger queries $y=H(x)$, inverter outputs $x'$, verifier accepts iff $H(x')=y$); `inverted A s H` is the set of images inverted by $A(s,\cdot)$; `crGame B a` is the salted collision game for $H:K\times X\to Y$ (adversary outputs $(x,x')$ on salt $a$; accept iff $x\ne x'$ and $H(a,x)=H(a,x')$).
-- source:
--   S. Coretti, Y. Dodis, S. Guo, J. Steinberger, Random oracles and non-uniformity, EUROCRYPT 2018, https://eprint.iacr.org/2017/937; Y. Dodis, S. Guo, J. Katz, Fixing cracks in the concrete: random oracles with auxiliary input, revisited, EUROCRYPT 2017, https://doi.org/10.1007/978-3-319-56614-6_16; D. Unruh, Random oracles and auxiliary input, CRYPTO 2007, https://eprint.iacr.org/2007/168

import Mathlib

/-!
# Random oracles with auxiliary input: presampling, one-wayness and salted collision resistance

* A random oracle is a uniformly random function `H : X → Y` between finite types
  (`N = |X|`, `M = |Y|`); probabilities are finite uniform averages (`prob`).
* Online algorithms are deterministic adaptive query trees `OComp Q R α`, evaluated against a
  function oracle (`OComp.eval`); `QueryBounded c T` says that `c` makes at most `T` queries
  whatever the oracle.
* An **auxiliary-input (AI-ROM) adversary** is a pair `(adv, A)`: `adv : (X → Y) → Fin (2^S)`
  is an arbitrary function of the whole oracle (the `S`-bit advice, fixed before any
  challenge is drawn), and `A s` is a `T`-query online algorithm that receives the advice `s`
  and the challenge.
* The **`P`-bit-fixing random oracle (BF-ROM)**: a partial assignment `f : X → Option Y`
  fixing at most `P` points (`fixedCard f ≤ P`), and `H` uniform among the functions that
  agree with `f` (`Consistent f`); `probBF` is the corresponding probability.
* Games are query trees returning `Bool` whose queries include the challenger's and the
  verifier's (combined query complexity), as in Coretti–Dodis–Guo–Steinberger.
* The one-wayness game `owGame` and the salted collision game `crGame`.
-/

namespace CityAIROM

/-- Probability of an event under the uniform distribution on a finite type
(`0` if the type is empty). -/
noncomputable def prob {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ)

/-! ## Oracle computations -/

/-- A deterministic computation with adaptive access to an oracle with queries `Q` and
answers `R`, as a query tree. -/
inductive OComp (Q R α : Type) : Type
  | ret : α → OComp Q R α
  | query : Q → (R → OComp Q R α) → OComp Q R α

namespace OComp

variable {Q R α β : Type}

/-- Sequential composition. -/
def bind : OComp Q R α → (α → OComp Q R β) → OComp Q R β
  | ret a, f => f a
  | query q k, f => query q (fun r => (k r).bind f)

/-- The output of `c` when its queries are answered by the function `O`. -/
def eval (O : Q → R) : OComp Q R α → α
  | ret a => a
  | query q k => eval O (k (O q))

/-- The queries made by `c` with oracle `O`, in order (with repetitions). -/
def queries (O : Q → R) : OComp Q R α → List Q
  | ret _ => []
  | query q k => q :: queries O (k (O q))

/-- `c` makes at most `T` queries, whatever the oracle. -/
def QueryBounded (c : OComp Q R α) (T : ℕ) : Prop :=
  ∀ O : Q → R, (c.queries O).length ≤ T

end OComp

/-! ## The bit-fixing random oracle -/

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- `H` agrees with the partial assignment `f` on every point that `f` fixes. -/
def Consistent (f : X → Option Y) (H : X → Y) : Prop :=
  ∀ x y, f x = some y → H x = y

/-- Number of points fixed by the partial assignment `f`. -/
def fixedCard (f : X → Option Y) : ℕ :=
  (Finset.univ.filter fun x => (f x).isSome).card

/-- Probability of `E H ω` in the bit-fixing random-oracle model with fixed points `f`:
`H` is uniform among the functions consistent with `f`, and the game coins `ω` are uniform
and independent of `H`. -/
noncomputable def probBF {Ω : Type} [Fintype Ω] (f : X → Option Y)
    (E : (X → Y) → Ω → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter fun p : (X → Y) × Ω => Consistent f p.1 ∧ E p.1 p.2).card : ℝ) /
    ((Finset.univ.filter fun p : (X → Y) × Ω => Consistent f p.1).card : ℝ)

/-- Probability of `E H ω` when `H` is uniform on the finite set `B` of functions and `ω` is
uniform and independent (`0` if `B` or `Ω` is empty). -/
noncomputable def probOn {Ω : Type} [Fintype Ω] (B : Finset (X → Y))
    (E : (X → Y) → Ω → Prop) : ℝ := by
  classical
  exact ((B ×ˢ (Finset.univ : Finset Ω)).filter fun p => E p.1 p.2).card /
    ((B.card : ℝ) * (Fintype.card Ω : ℝ))

/-! ## One-wayness -/

/-- The one-wayness game with online inverter `B` and challenge point `x`: the challenger
queries `y = H x`, the inverter runs on `y` and outputs `x'`, and the verifier queries
`H x'` and accepts iff `H x' = y`. If `B y` makes at most `T` queries, the whole game makes at
most `T + 2`. -/
def owGame (B : Y → OComp X Y X) (x : X) : OComp X Y Bool :=
  .query x fun y => (B y).bind fun x' => .query x' fun y' => .ret (decide (y' = y))

/-- The set of images `y` on which the inverter with advice `s` returns a preimage of `y`
under `H`. -/
def inverted {S : ℕ} (A : Fin (2 ^ S) → Y → OComp X Y X) (s : Fin (2 ^ S)) (H : X → Y) :
    Finset Y :=
  Finset.univ.filter fun y => H ((A s y).eval H) = y

/-! ## Salted collision resistance -/

/-- The salted collision-resistance game for `H : K × X → Y` with online adversary `B` and
salt `a`: the adversary receives `a` and outputs `(x, x')`; the verifier queries `H (a, x)`
and `H (a, x')` and accepts iff `x ≠ x'` and the two values agree. If `B a` makes at most `T`
queries, the whole game makes at most `T + 2`. -/
def crGame {K : Type} (B : K → OComp (K × X) Y (X × X)) (a : K) :
    OComp (K × X) Y Bool :=
  (B a).bind fun p => .query (a, p.1) fun y₁ => .query (a, p.2) fun y₂ =>
    .ret (decide (p.1 ≠ p.2 ∧ y₁ = y₂))

end CityAIROM


