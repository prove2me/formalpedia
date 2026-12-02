-- Prove2me | Definitions.hex_9a.hex_8b.Def_CityCBC
-- name    : CityCBC
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-01T00:50:26.392186+00:00
-- url     : https://prove2.me/theorems/9a8bd4af-e290-5f03-b535-67bd2274531e
-- title:
--   CBC-MAC model: oracle programs, advantages, CBC, ECBC
-- statement:
--   Finite concrete-security model. Blocks form a finite abelian group $G$. `OComp X Y α` are deterministic adaptive oracle programs (query trees) with `eval` (output) and `transcript` (queries and answers); `bind` and `simulate` (black-box oracle substitution). `prob` is the uniform counting probability; `adv D O₁ O₂` the distinguishing advantage; `prfAdv F B` compares $F_k$ with a uniform random function; `twoKey F` packages two independent keys. Messages `Msg G ℓ` are a length $n \le \ell$ and $n$ blocks. $\mathrm{cbc}_\pi$ folds $y \mapsto \pi(y+x)$ from $0$; `cbcIn` is the block-function input at the last block; `cbcMac`, `ecbc`; `nodes S` the nonempty prefixes of $S$. Query restrictions: `NonemptyQueries`, `PrefixFree`, `NoRepeat`, each against every oracle.
-- source:
--   Bellare–Kilian–Rogaway, JCSS 61(3) 2000, https://doi.org/10.1006/jcss.1999.1694; Black–Rogaway, J. Cryptology 18(2) 2005, https://doi.org/10.1007/s00145-004-0016-3

import Mathlib

/-!
# Cryptology City: CBC-MAC

Finite, concrete-security model for CBC-MAC and its variants. Blocks are elements of a
finite abelian group `G` (for `n`-bit blocks take `G = Fin n → ZMod 2`, so `|G| = 2ⁿ`
and `+` is XOR). All randomness is uniform over finite types, and distinguishers are
deterministic adaptive oracle algorithms with unbounded computation (a randomized
distinguisher is an average of deterministic ones).
-/

namespace CityCBC

/-- Probability of an event when the outcome is uniform on a finite type. -/
noncomputable def prob {Ω : Type*} [Fintype Ω] (P : Ω → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter P).card : ℝ) / (Fintype.card Ω : ℝ)

/-- A deterministic oracle algorithm with oracle `X → Y` and output in `α`,
as an adaptive query tree. -/
inductive OComp (X Y α : Type) where
  | ret : α → OComp X Y α
  | query : X → (Y → OComp X Y α) → OComp X Y α

namespace OComp

variable {X Y α : Type}

/-- The output of `c` when run with oracle `O`. -/
def eval (O : X → Y) : OComp X Y α → α
  | ret a => a
  | query x k => eval O (k (O x))

/-- The transcript of `c` run with oracle `O`: its queries and the answers, in order. -/
def transcript (O : X → Y) : OComp X Y α → List (X × Y)
  | ret _ => []
  | query x k => (x, O x) :: transcript O (k (O x))

/-- Sequential composition: run `c`, then continue with `f` applied to its output. -/
def bind {β : Type} : OComp X Y β → (β → OComp X Y α) → OComp X Y α
  | ret b, f => f b
  | query x k, f => query x fun y => bind (k y) f

/-- Black-box oracle substitution: run `c`, answering each of its queries `x` by running
the subroutine `impl x`, which itself queries an oracle `X' → Y'`. -/
def simulate {X' Y' : Type} (impl : X → OComp X' Y' Y) : OComp X Y α → OComp X' Y' α
  | ret a => ret a
  | query x k => bind (impl x) fun y => simulate impl (k y)

/-- `c` makes at most `q` oracle queries, whatever the oracle. -/
def QueryBounded (c : OComp X Y α) (q : ℕ) : Prop :=
  ∀ O : X → Y, (c.transcript O).length ≤ q

end OComp

/-- A distinguisher: a deterministic oracle algorithm outputting a bit. -/
abbrev Dist (X Y : Type) := OComp X Y Bool

/-- The distinguishing advantage of `D` between the oracles `O₁ ω₁` (`ω₁` uniform on
`Ω₁`) and `O₂ ω₂` (`ω₂` uniform on `Ω₂`). -/
noncomputable def adv {X Y Ω₁ Ω₂ : Type} [Fintype Ω₁] [Fintype Ω₂] (D : Dist X Y)
    (O₁ : Ω₁ → X → Y) (O₂ : Ω₂ → X → Y) : ℝ :=
  |prob (fun ω => D.eval (O₁ ω) = true) - prob (fun ω => D.eval (O₂ ω) = true)|

/-- PRF advantage of `B` against the keyed family `F : K → X → Y`: `F k` for a uniform
key `k` versus a uniform random function `X → Y`. -/
noncomputable def prfAdv {K X Y : Type} [Fintype K] [Fintype X] [DecidableEq X] [Fintype Y]
    (F : K → X → Y) (B : Dist X Y) : ℝ :=
  adv B F (fun f : X → Y => f)

/-- Two independent keys of `F` as one keyed family with oracle `Bool × X → Y`: the query
`(false, x)` is answered by `F k₁ x` and `(true, x)` by `F k₂ x`. Its ideal counterpart, a
uniform random function on `Bool × X`, is a pair of independent random functions. -/
def twoKey {K X Y : Type} (F : K → X → Y) (k : K × K) (bx : Bool × X) : Y :=
  F (if bx.1 then k.2 else k.1) bx.2

/-! ## Messages and CBC-MAC -/

/-- Messages of at most `ℓ` blocks of `B`: a length `n ≤ ℓ` and the `n` blocks. -/
abbrev Msg (B : Type) (ℓ : ℕ) : Type := Σ n : Fin (ℓ + 1), (Fin n.val → B)

/-- The blocks of a message, as a list. -/
def Msg.toList {B : Type} {ℓ : ℕ} (x : Msg B ℓ) : List B := List.ofFn x.2

variable {G : Type} [AddCommGroup G]

/-- Raw CBC chaining with block function `π`: starting from `y = 0`, each block `x`
updates `y ↦ π (y + x)`. So `cbc π [x₁, …, xₘ] = π (⋯ π (π x₁ + x₂) ⋯ + xₘ)`, and the
empty list gives `0`. -/
def cbc (π : G → G) (l : List G) : G := l.foldl (fun y x => π (y + x)) 0

/-- The input on which `π` is called when processing the last block of `l`:
`cbcIn π (u ++ [x]) = cbc π u + x`, so that `cbc π (u ++ [x]) = π (cbcIn π (u ++ [x]))`.
(For the empty list it is `0`.) -/
def cbcIn (π : G → G) (l : List G) : G := cbc π l.dropLast + l.getLastD 0

/-- CBC-MAC with block function `π`, on messages of at most `ℓ` blocks. -/
def cbcMac {ℓ : ℕ} (π : G → G) (x : Msg G ℓ) : G := cbc π x.toList

/-- Encrypted CBC-MAC (ECBC): `π₂` applied to the CBC-MAC of the message under `π₁`. -/
def ecbc {ℓ : ℕ} (π₁ π₂ : G → G) (x : Msg G ℓ) : G := π₂ (cbc π₁ x.toList)

/-- The nonempty prefixes of the lists in `S`: the nodes of the trie that CBC-MAC
evaluates when it processes every list in `S` (each node `u` is one call of the block
function, on input `cbcIn π u`). -/
def nodes [DecidableEq G] (S : Finset (List G)) : Finset (List G) :=
  S.biUnion fun m => (m.inits.filter fun u => u ≠ []).toFinset

/-! ## Query restrictions -/

/-- Every query `D` makes, against any oracle, is a nonempty message. -/
def NonemptyQueries {ℓ : ℕ} {Y α : Type} (D : OComp (Msg G ℓ) Y α) : Prop :=
  ∀ O : Msg G ℓ → Y, ∀ p ∈ D.transcript O, p.1.toList ≠ []

/-- `D` never makes a query that is a prefix of another of its queries (in particular it
never repeats a query), against any oracle. -/
def PrefixFree {ℓ : ℕ} {Y α : Type} (D : OComp (Msg G ℓ) Y α) : Prop :=
  ∀ O : Msg G ℓ → Y, ((D.transcript O).map Prod.fst).Pairwise
    fun x y => ¬ x.toList <+: y.toList ∧ ¬ y.toList <+: x.toList

/-- `D` never repeats a query, against any oracle. -/
def NoRepeat {X Y α : Type} (D : OComp X Y α) : Prop :=
  ∀ O : X → Y, ((D.transcript O).map Prod.fst).Nodup

end CityCBC


