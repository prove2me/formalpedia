-- Prove2me | Definitions.hex_f6.hex_f4.Def_LubyRackoff
-- name    : LubyRackoff
-- status  : Definition
-- author  : @axhoover
-- created : 2026-11-30T20:25:44.812623+00:00
-- url     : https://prove2.me/theorems/f6f47fe8-3154-53cf-b856-90c3c9696ab5
-- title:
--   Feistel networks, oracle distinguishers and PRP/PRF advantages
-- statement:
--   Model for the Luby–Rackoff theorems. $G$ is a finite abelian group with $N=|G|$, and blocks are pairs $(L,R)\in G\times G$.
--
--   - $\mathrm{prob}(P)$ is the probability of $P$ under the uniform distribution on a finite type.
--   - An **oracle algorithm** with oracle $X\to Y$ is an adaptive query tree: it either returns a value or queries $x\in X$ and continues depending on the answer. `eval O` runs it against $O$, `transcript O` lists its (query, answer) pairs, and `QueryBounded q` means every run against every oracle makes at most $q$ queries. A **distinguisher** returns a bit.
--   - $\mathrm{adv}(D,\mathcal O_1,\mathcal O_2)=|\Pr_{\omega_1}[D^{\mathcal O_1(\omega_1)}=1]-\Pr_{\omega_2}[D^{\mathcal O_2(\omega_2)}=1]|$, with $\omega_i$ uniform.
--   - The Feistel round is $\psi_f(L,R)=(R,L+f(R))$, a permutation with inverse $(L',R')\mapsto(R'-f(L'),L')$. The network $\Psi(f_0,\dots,f_{k-1})$ applies $\psi_{f_0}$ first and $\psi_{f_{k-1}}$ last.
--   - `prpAdv k D`: $D$ makes forward queries to $\Psi(f_0,\dots,f_{k-1})$ with independent uniform $f_i:G\to G$, versus a uniform permutation $\pi$ of $G\times G$. `sprpAdv k D`: the same, but $D$ queries $\mathrm{inl}\,x\mapsto P(x)$ and $\mathrm{inr}\,y\mapsto P^{-1}(y)$.
--   - `prfAdv F B`: $F_\kappa$ for a uniform key $\kappa\in K$, versus a uniform function $G\to G$. `prpAdvF F k D` and `sprpAdvF F k D`: as above, with round functions $F_{\kappa_0},\dots,F_{\kappa_{k-1}}$ for independent uniform keys.
-- source:
--   Luby–Rackoff, SIAM J. Comput. 17(2) 1988, https://doi.org/10.1137/0217022

import Mathlib

/-!
# Feistel networks and pseudorandom permutations

Information-theoretic model for the Luby–Rackoff theorems. Blocks are pairs `(L, R)`
of elements of a finite abelian group `G` (for `n`-bit halves take
`G = Fin n → ZMod 2`, so `|G| = 2ⁿ` and `+` is XOR). All randomness is uniform over
finite types, and distinguishers are deterministic adaptive oracle algorithms with
unbounded computation.
-/

namespace LubyRackoff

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
  |prob (fun ω => (D.eval (O₁ ω)) = true) - prob (fun ω => (D.eval (O₂ ω)) = true)|

/-- Forward access to a permutation. -/
def fwd {β : Type} (π : Equiv.Perm β) : β → β := π

/-- Two-sided access to a permutation: `inl x ↦ π x` and `inr y ↦ π⁻¹ y`. -/
def both {β : Type} (π : Equiv.Perm β) : β ⊕ β → β := Sum.elim π π.symm

variable {G : Type} [AddCommGroup G]

/-- One Feistel round with round function `f`: `(L, R) ↦ (R, L + f R)`. -/
def round (f : G → G) : Equiv.Perm (G × G) where
  toFun x := (x.2, x.1 + f x.2)
  invFun y := (y.2 - f y.1, y.1)
  left_inv x := by simp
  right_inv y := by simp

/-- The `k`-round Feistel network `Ψ(f₀, …, f_{k-1})`: round `f₀` first. -/
def feistel {k : ℕ} (f : Fin k → G → G) : Equiv.Perm (G × G) :=
  (List.ofFn fun i => round (f i)).foldl (fun acc r => acc.trans r) (Equiv.refl _)

/-- Advantage of `D` (forward queries only) in telling the `k`-round Feistel network with
independent uniform round functions from a uniform permutation of `G × G`. -/
noncomputable def prpAdv [Fintype G] [DecidableEq G] (k : ℕ) (D : Dist (G × G) (G × G)) : ℝ :=
  adv D (fun f : Fin k → G → G => fwd (feistel f)) (fun π : Equiv.Perm (G × G) => fwd π)

/-- As `prpAdv`, but `D` may also query the inverse permutation. -/
noncomputable def sprpAdv [Fintype G] [DecidableEq G] (k : ℕ)
    (D : Dist ((G × G) ⊕ (G × G)) (G × G)) : ℝ :=
  adv D (fun f : Fin k → G → G => both (feistel f)) (fun π : Equiv.Perm (G × G) => both π)

/-- PRF advantage of `B` against the keyed family `F`: `F κ` for a uniform key `κ`
versus a uniform function `G → G`. -/
noncomputable def prfAdv [Fintype G] [DecidableEq G] {K : Type} [Fintype K] (F : K → G → G)
    (B : Dist G G) : ℝ :=
  adv B F (fun f : G → G => f)

/-- PRP advantage of `D` against the `k`-round Feistel network keyed by `k` independent
uniform keys of `F`. -/
noncomputable def prpAdvF [Fintype G] [DecidableEq G] {K : Type} [Fintype K]
    (F : K → G → G) (k : ℕ) (D : Dist (G × G) (G × G)) : ℝ :=
  adv D (fun κ : Fin k → K => fwd (feistel fun i => F (κ i)))
    (fun π : Equiv.Perm (G × G) => fwd π)

/-- Strong-PRP (forward and inverse queries) version of `prpAdvF`. -/
noncomputable def sprpAdvF [Fintype G] [DecidableEq G] {K : Type} [Fintype K]
    (F : K → G → G) (k : ℕ) (D : Dist ((G × G) ⊕ (G × G)) (G × G)) : ℝ :=
  adv D (fun κ : Fin k → K => both (feistel fun i => F (κ i)))
    (fun π : Equiv.Perm (G × G) => both π)

end LubyRackoff


