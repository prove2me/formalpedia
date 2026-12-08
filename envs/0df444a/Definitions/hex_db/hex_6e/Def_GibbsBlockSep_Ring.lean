-- Prove2me | Definitions.hex_db.hex_6e.Def_GibbsBlockSep_Ring
-- name    : GibbsBlockSep_Ring
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:25:35.601791+00:00
-- url     : https://prove2.me/theorems/db6e5073-8ca1-5e44-bad2-55362d2fb78d
-- title:
--   Qubit ring: site labels modulo $N$, cyclic intervals, product operators, Loewner order, cut separability, partial trace
-- statement:
--   The ring of $N\ge1$ qubits has sites labelled $1,\dots,N$, labels read modulo $N$ (so label $N+1$ is site $1$). `siteOf N z` is the site with label $z\in\mathbb Z$ and `cyc N a b` is the cyclic interval $[a,b]=\{a,a+1,\dots,b\}$ (empty if $b<a$, the whole ring if $b-a+1\ge N$); `chainWin N lo hi` is the non-wrapping interval $[lo,hi]\cap[1,N]$ of an open chain.
--
--   For single-qubit operators $\tau_i$, `siteProd τ` is $\tau_1\otimes\cdots\otimes\tau_N$, and `embedOn S τ` replaces $\tau_i$ by $\mathbb 1$ off $S$, so `siteProd (embedOn S τ)` is $\bigotimes_{i\in S}\tau_i\otimes\mathbb 1$. A single-qubit state is a PSD $2\times2$ matrix of trace $1$. `LoewnerLE A B` is $A\preceq B$, i.e. $B-A\succeq0$. `IsSepAcross X Sl Sr` says $X=\sum_i L_iR_i$, a finite sum with $L_i\succeq0$ supported on $S_l$ and $R_i\succeq0$ supported on $S_r$ (for disjoint $S_l,S_r$ this is $X=\sum_i L_i\otimes R_i\otimes\mathbb 1$, separability across the cut). `ptraceOnto S X` is the partial trace $\operatorname{tr}_{S^c}X$, and `lprod f a len` the ordered product $f(a)f(a+1)\cdots f(a+len-1)$.
-- source:
--   Pilatowsky-Cameo, Styliaris, Bakshi, Malz, One-dimensional quantum Gibbs states in constant circuit depth, arXiv:2609.35973v1, p. 2 (ring, [a, b] := {a, …, b}), footnote [63], p. 6 (cyclic intervals in Definition A1)

import Mathlib
import Definitions.hex_7d.hex_96.Def_ThermalMPSChain_Chain
import Definitions.hex_68.hex_04.Def_ThermalMPSChain_Entanglement

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

noncomputable section

namespace GibbsBlockSep

open Classical
open ThermalMPSChain

/-- Site labels on the ring of `N` qubits (p. 2 and footnote [63]): the paper labels the sites
`1, …, N` and reads every label modulo `N`. The integer label `z` is the qubit with index
`(z - 1) mod N` of `Fin N`; so labels `1, …, N` are the indices `0, …, N - 1`, and label `N + 1`
is again site `1`. -/
def siteOf (N : ℕ) [NeZero N] (z : ℤ) : Fin N :=
  ⟨((z - 1) % (N : ℤ)).toNat, by
    have hN : (0 : ℤ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have h1 := Int.emod_nonneg (z - 1) hN.ne'
    have h2 := Int.emod_lt_of_pos (z - 1) hN
    omega⟩

/-- The cyclic interval `[a, b] = {a, a+1, …, b}` of the ring, labels read modulo `N`
(footnote [63], Definition A1). It is empty when `b < a` and the whole ring when `b - a + 1 ≥ N`. -/
def cyc (N : ℕ) [NeZero N] (a b : ℤ) : Finset (Fin N) := (Finset.Icc a b).image (siteOf N)

/-- The non-wrapping interval `[lo, hi] ∩ [1, N]` of an open chain of `N` qubits (sites `1, …, N`,
index `i : Fin N` is site `i + 1`); empty when `hi < lo`. -/
def chainWin (N : ℕ) (lo hi : ℤ) : Finset (Fin N) :=
  Finset.univ.filter (fun i : Fin N => lo ≤ (i.val : ℤ) + 1 ∧ (i.val : ℤ) + 1 ≤ hi)

/-- The product operator `τ₁ ⊗ τ₂ ⊗ ⋯ ⊗ τ_N` of single-qubit operators. -/
def siteProd {N : ℕ} (τ : Fin N → Matrix (Fin 2) (Fin 2) ℂ) : Op N :=
  fun x y => ∏ i, τ i (x i) (y i)

/-- The single-qubit operators `τ` on the sites of `S` and the identity elsewhere: `siteProd (embedOn S τ)`
is the product operator `⊗_{i ∈ S} τ_i` on the qubits of `S`, tensored with `1` on the rest. -/
def embedOn {N : ℕ} (S : Finset (Fin N)) (τ : Fin N → Matrix (Fin 2) (Fin 2) ℂ) :
    Fin N → Matrix (Fin 2) (Fin 2) ℂ :=
  fun i => if i ∈ S then τ i else 1

/-- A single-qubit density matrix: positive semidefinite with unit trace. -/
def IsQubitState (τ : Matrix (Fin 2) (Fin 2) ℂ) : Prop := τ.PosSemidef ∧ τ.trace = 1

/-- The Loewner order `A ⪯ B`: `B - A` is positive semidefinite. -/
def LoewnerLE {N : ℕ} (A B : Op N) : Prop := (B - A).PosSemidef

/-- `X` is separable across the cut `Sl : Sr`: `X = ∑_i L_i ⊗ R_i`, a finite sum, with every `L_i`
positive semidefinite and supported on `Sl` and every `R_i` positive semidefinite and supported on
`Sr` (operators on the whole ring, the identity elsewhere, so `L_i R_i = L_i ⊗ R_i ⊗ 1` when
`Sl`, `Sr` are disjoint). -/
def IsSepAcross {N : ℕ} (X : Op N) (Sl Sr : Finset (Fin N)) : Prop :=
  ∃ (T : ℕ) (L R : Fin T → Op N),
    (∀ i, (L i).PosSemidef ∧ IsSupportedOn (L i) (Sl : Set (Fin N)) ∧
      (R i).PosSemidef ∧ IsSupportedOn (R i) (Sr : Set (Fin N))) ∧
    X = ∑ i, L i * R i

/-- The partial trace onto the qubits of `S`: `tr_{Sᶜ} X`, an operator on the qubits of `S`. -/
def ptraceOnto {N : ℕ} (S : Finset (Fin N)) (X : Op N) : Matrix (S → Fin 2) (S → Fin 2) ℂ :=
  fun a a' => ∑ b : (Sᶜ : Finset (Fin N)) → Fin 2, X (mergeConfig S a b) (mergeConfig S a' b)

/-- The ordered product `f a · f (a+1) ⋯ f (a+len-1)` of a family of operators. -/
def lprod {N : ℕ} (f : ℕ → Op N) (a len : ℕ) : Op N := ((List.range' a len).map f).prod

end GibbsBlockSep


