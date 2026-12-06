-- Prove2me | Definitions.hex_59.hex_76.Def_QEDE018_witness
-- name    : QEDE018_witness
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T18:07:10.561132+00:00
-- url     : https://prove2.me/theorems/5976027d-fa44-572d-8680-66f570a50229
-- title:
--   Injective periodic witnesses for random Wang tiles
-- statement:
--   Let $T=(T_1,\dots,T_n)$ be a tuple of Wang tiles over the colour set $[c]=\{0,\dots,c-1\}$; tile $T_i$ has north, east, south and west colours $N(T_i),E(T_i),S(T_i),W(T_i)$, and tiles may not be rotated. The tuple tiles $\mathbb Z^2$ if there is a placement $f:\mathbb Z^2\to[n]$ with $E(T_{f(x,y)})=W(T_{f(x+1,y)})$ and $N(T_{f(x,y)})=S(T_{f(x,y+1)})$ for all $x,y$. Write $P_c(n)$ for the probability that $n$ independent tiles, all of whose $4n$ edge colours are independent and uniform on $[c]$, tile $\mathbb Z^2$ (the definition `tileProb` of QED-E018).
--
--   An injective periodic witness of size $a\ge1$ for $T$ consists of an injective labelling $\varphi:[a]\to[n]$ and two commuting permutations $r,u$ of $[a]$ generating a transitive action, such that $$E(T_{\varphi(t)})=W(T_{\varphi(r t)}),\qquad N(T_{\varphi(t)})=S(T_{\varphi(u t)})\qquad(t\in[a]).$$ Write $Q_c(n,K)$ for the probability that $n$ uniformly random tiles have such a witness of some size $1\le a\le K$ (`witProb c n K`). For $a\ge1$ let $w(a)$ be the number of ordered pairs of commuting permutations of $[a]$ generating a transitive action, $\kappa(a)=w(a)/a!$, and $\mu_K(\lambda)=\sum_{a=1}^{K}\kappa(a)\lambda^a$.
--
--   A witness yields the periodic tiling $(x,y)\mapsto\varphi(r^x u^y t_0)$, whose fundamental domain uses $a$ distinct tiles; its period lattice is the stabiliser of $t_0$, of index $a$. These objects describe the periodic tilings that dominate the random Wang tile problem: the number of witnesses of size $a$ among $n\approx\lambda c^2$ random tiles has mean tending to $\kappa(a)\lambda^a$.
--
--   **Formalization Note** Edges are indexed $0=N$, $1=E$, $2=S$, $3=W$ as in the QED-E018 statement file; transitivity is stated as: for all $s,t$ there are integers $x,y$ with $(r^x u^y)(s)=t$.
-- source:
--   Intermediate result toward the QED-E018 open problem (Random Wang tiles), https://floration.github.io/QED/#QED-E018; mission https://prove2.me/missions/QED-E018%3A_Random_Wang_tiles

import Mathlib
import Definitions.hex_e1.hex_3e.Def_QED_E018

/-!
Periodic witnesses for random Wang tiles (QED-E018).

An injective periodic witness of size `a` for a tuple `T` of Wang tiles is an injective labelling
`φ : Fin a ↪ Fin n` together with two commuting permutations `r u` of `Fin a` generating a transitive
action, such that the tile labelled `φ t` matches the tile labelled `φ (r t)` on its east side and the
tile labelled `φ (u t)` on its north side. The map `(x, y) ↦ φ ((r ^ x * u ^ y) t₀)` is then a periodic
tiling of `ℤ²` whose fundamental domain uses `a` distinct tiles.
-/

namespace OpenProblems.QEDE018
noncomputable section

/-- `r` and `u` generate a transitive action on `Fin a`. -/
def IsTransitivePair {a : ℕ} (r u : Equiv.Perm (Fin a)) : Prop :=
  ∀ s t : Fin a, ∃ x y : ℤ, (r ^ x * u ^ y) s = t

/-- `(φ, r, u)` is an injective periodic witness for the tile tuple `T`. -/
def IsPeriodicWitness {c n a : ℕ} (T : Fin n → Fin 4 → Fin c) (φ : Fin a ↪ Fin n)
    (r u : Equiv.Perm (Fin a)) : Prop :=
  Commute r u ∧ IsTransitivePair r u ∧
    ∀ t : Fin a, T (φ t) 1 = T (φ (r t)) 3 ∧ T (φ t) 0 = T (φ (u t)) 2

/-- `T` has an injective periodic witness of some size `a` with `1 ≤ a ≤ K`. -/
def HasSmallWitness {c n : ℕ} (T : Fin n → Fin 4 → Fin c) (K : ℕ) : Prop :=
  ∃ a : ℕ, 1 ≤ a ∧ a ≤ K ∧
    ∃ (φ : Fin a ↪ Fin n) (r u : Equiv.Perm (Fin a)), IsPeriodicWitness T φ r u

/-- Probability that `n` uniformly random Wang tiles over `c` colours have an injective periodic
witness of size at most `K`. -/
def witProb (c n K : ℕ) : ℝ :=
  (Nat.card {T : Fin n → Fin 4 → Fin c // HasSmallWitness T K} : ℝ) / (c : ℝ) ^ (4 * n)

/-- Number of ordered pairs of commuting permutations of `Fin a` generating a transitive action. -/
def transitivePairCount (a : ℕ) : ℕ :=
  Nat.card {p : Equiv.Perm (Fin a) × Equiv.Perm (Fin a) // Commute p.1 p.2 ∧ IsTransitivePair p.1 p.2}

/-- `κ(a) = transitivePairCount a / a!`; the expected number of witnesses of size `a` is
asymptotically `κ(a) λ^a`. -/
def witnessWeight (a : ℕ) : ℝ := (transitivePairCount a : ℝ) / (a.factorial : ℝ)

/-- `μ_K(λ) = ∑_{a=1}^{K} κ(a) λ^a`, the limiting expected number of witnesses of size at most `K`. -/
def witnessMean (l : ℝ) (K : ℕ) : ℝ := ∑ a ∈ Finset.Icc 1 K, witnessWeight a * l ^ a

end
end OpenProblems.QEDE018


