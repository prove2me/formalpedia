-- Prove2me | Definitions.hex_ab.hex_12.Def_RealTsirelson_FinProtocol
-- name    : RealTsirelson_FinProtocol
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:36.513192+00:00
-- url     : https://prove2.me/theorems/ab12b038-5048-5356-b4c5-ff02fa3cfa32
-- title:
--   Finite multipartite protocols, their real counterparts, and superselected protocols (Definition 19)
-- statement:
--   A protocol on $n$ subsystems with $T$ rounds of channels (Section 4.2.1): stage $t\in\{0,\dots,T\}$ has local dimensions $d^{(t)}_{A_i}$ (they may change between rounds; $1$ means discarded); the initial state $\rho^{(0)}$ acts on $\bigotimes_i\mathbb C^{d^{(0)}_i}$; round $t$ has a partition $P^{(t)}$ of the subsystems into blocks and the round channel is the Kronecker product of block channels $\Phi^{(t)}_{P_k}$ (Eq. (143)); only the last stage is measured, party $i$ choosing a setting $x_i\in X_i$ and obtaining $a_i\in A_i(x_i)$ from a POVM $\{E^i_{a_i|x_i}\}$, with
--   $$p(\boldsymbol a|\boldsymbol x)=\operatorname{Tr}\Big[\Big(\bigotimes_i E^i_{a_i|x_i}\Big)\,\Phi^{(T)}\circ\dots\circ\Phi^{(1)}(\rho^{(0)})\Big]\quad\text{(Eq. (144))}.$$
--   The protocol is a valid QT protocol when $\rho^{(0)}$ is a state, every block channel is CPTP and every final family is a POVM.
--
--   It is **superselected** by a group $G$ (Definition 19) with unitary representations $U^{(t)}_i$ of $G$ on every local space when, for every $g$: $\rho^{(0)}$ is invariant under $\bigotimes_iU^{(0)}_i(g)$ (149a), every $E^i_{a|x}$ is invariant under $U^{(T)}_i(g)$ (149b), and every block channel satisfies $\mathcal U_{\rm out}(g)\circ\Phi^{(t)}_{P_k}=\Phi^{(t)}_{P_k}\circ\mathcal U_{\rm in}(g)$ with the on-site actions $\bigotimes_{i\in P_k}U_i(g)$ on the block's output and input spaces (149c).
--
--   The **real counterpart** built from a real initial state, a block-channel map and an effect map keeps the same partitions and recombines the real block channels by the Kronecker product over the same blocks; subsystem $i$ with complex space $\mathbb C^d$ gets real space $\mathbb R^2\otimes\mathbb R^d$. Its probabilities are $\operatorname{Tr}[(\bigotimes_i\tilde E^i_{a_i|x_i})\tilde\Phi^{(T)}\circ\dots\circ\tilde\Phi^{(1)}(\tilde\rho^{(0)})]$.
--
--   **Formalization Note** The superscripts $P^{(t)}_k$, $P^{(t-1)}_k$ in (149c) are read as the block's output and input systems. Blocks of a partition may be empty (the trivial one-dimensional block space). Complex probabilities are $\operatorname{Re}\operatorname{Tr}$.
-- source:
--   arXiv:2610.06767v1, Section 4.2.1, Eqs. (143)–(146), pp. 32–33, and Section 4.2.2, Eq. (148) and Definition 19, Eqs. (149a)–(149c), p. 33

import Mathlib
import Definitions.hex_68.hex_98.Def_RealQT_blockKron
import Definitions.hex_ee.hex_70.Def_RealQT_IsDensity
import Definitions.hex_12.hex_b8.Def_RealQT_stdMap
import Definitions.hex_b3.hex_6e.Def_RealQT_AdaptiveProtocol

open scoped Kronecker Matrix ComplexOrder

namespace RealTsirelson

/-!
# Finite multipartite protocols and superselected protocols (Section 4.2.1, Definition 19)

T. Hoffreumon and M. P. Woods, *Fermions and the Tsirelson Problem in Real Quantum Theory*,
arXiv:2610.06767v1, Section 4.2.1, Eqs. (143)–(146) (pp. 32–33), and Section 4.2.2, Eq. (148) and
Definition 19, Eqs. (149a)–(149c) (p. 33).

A protocol on `n` subsystems `A_1, …, A_n` starts in a state `ρ⁽⁰⁾` and undergoes `T` rounds of
channels. Stage `t ∈ {0, …, T}` has local dimensions `d⁽ᵗ⁾_{A_i}` (`dim t i`; they may change
between rounds, `1` meaning discarded). Round `t` (from stage `t` to stage `t + 1`) has a partition
`P⁽ᵗ⁾` of the subsystems into blocks, given by a labelling `part t : Fin n → Fin (nb t)`, and the
round channel is the Kronecker product of block channels `Φ⁽ᵗ⁾_{P_k}` (Eq. (143)), each acting on
the subsystems of its block (`RealQT.blockMap`). Only the last stage is measured: party `i`
chooses a setting `x_i ∈ X_i` and obtains an outcome `a_i ∈ A_i(x_i)` from the POVM
`{E^i_{a_i|x_i}}` (Section 4.2.1's simplifications, p. 32), and
`p(a|x) = Tr[(⊗_i E^i_{a_i|x_i}) Φ⁽ᵀ⁾ ∘ ⋯ ∘ Φ⁽¹⁾(ρ⁽⁰⁾)]` (Eq. (144)).

A protocol is superselected by a group `G` (Definition 19) when, for unitary representations
`U⁽ᵗ⁾_i` of `G` on every local space, `ρ⁽⁰⁾` is invariant under `⊗_i U⁽⁰⁾_i(g)` (149a), every final
effect `E^i_{a|x}` is invariant under `U⁽ᵀ⁾_i(g)` (149b), and every block channel is equivariant,
`𝒰_{out}(g) ∘ Φ⁽ᵗ⁾_{P_k} = Φ⁽ᵗ⁾_{P_k} ∘ 𝒰_{in}(g)` with the on-site actions `⊗_{i ∈ P_k} U_i(g)` on
the block's output and input spaces (149c), for every `g`.

The real counterpart of a protocol, built component-wise by a state map, an effect map and a
block-channel map (`RealQT.ChannelMapFamily`), keeps the same partitions and recombines the real
block channels by the Kronecker product over the same blocks (`rqtProb`); subsystem `i` with
complex space `ℂ^d` has real space `ℝ² ⊗ ℝ^d` (index `Fin 2 × Fin d`).

**Formalization Note.**
* The superscripts `P⁽ᵗ⁾_k`, `P⁽ᵗ⁻¹⁾_k` in (149c) are read as the block's output and input
  systems (the same block of subsystems, at the stage after and before the round).
* Blocks of a partition are not required to be nonempty; an empty block carries the trivial
  one-dimensional space and its only channel, the identity.
* Probabilities are `Re Tr[…]` over `ℂ` and `Tr[…]` over `ℝ`.
-/

/-- Kronecker product over a finite family of factors, `⊗_{i ∈ F} M_i`. -/
def kronPi {R : Type*} [CommMonoid R] {F : Type*} [Fintype F] {κ : F → Type*}
    (M : ∀ i, Matrix (κ i) (κ i) R) : Matrix (∀ i, κ i) (∀ i, κ i) R :=
  Matrix.of fun x y => ∏ i, M i (x i) (y i)

/-- A finite protocol on `n` subsystems with `T` rounds of channels followed by local
measurements (Section 4.2.1). -/
structure FinProtocol (n T : ℕ) where
  /-- local dimension `d⁽ᵗ⁾_{A_i}` of subsystem `i` at stage `t` -/
  dim : Fin (T + 1) → Fin n → ℕ
  /-- initial state `ρ⁽⁰⁾` on `⊗_i ℂ^{d⁽⁰⁾_i}` -/
  ρ0 : Matrix (∀ i, Fin (dim 0 i)) (∀ i, Fin (dim 0 i)) ℂ
  /-- number of blocks `m_t` of the partition of round `t` -/
  nb : Fin T → ℕ
  /-- the partition `P⁽ᵗ⁾`: subsystem `i` belongs to block `part t i` -/
  part : (t : Fin T) → Fin n → Fin (nb t)
  /-- the block channels `Φ⁽ᵗ⁾_{P_k}` -/
  chan : (t : Fin T) → (s : Fin (nb t)) →
    Matrix (RealQT.BlockSpace (fun i => Fin (dim t.castSucc i)) (part t) s)
        (RealQT.BlockSpace (fun i => Fin (dim t.castSucc i)) (part t) s) ℂ →
      Matrix (RealQT.BlockSpace (fun i => Fin (dim t.succ i)) (part t) s)
        (RealQT.BlockSpace (fun i => Fin (dim t.succ i)) (part t) s) ℂ
  /-- finite settings `X_i` of party `i` -/
  X : Fin n → Type
  [xfin : ∀ i, Fintype (X i)]
  /-- finite outcomes `A_i(x_i)` of party `i` under setting `x_i` -/
  A : (i : Fin n) → X i → Type
  [afin : ∀ i x, Fintype (A i x)]
  /-- final POVM elements `E^i_{a|x}` on `ℂ^{d⁽ᵀ⁾_i}` -/
  eff : (i : Fin n) → (x : X i) → A i x →
    Matrix (Fin (dim (Fin.last T) i)) (Fin (dim (Fin.last T) i)) ℂ

attribute [instance] FinProtocol.xfin FinProtocol.afin

namespace FinProtocol

variable {n T : ℕ}

/-- `P` is a valid QT protocol: `ρ⁽⁰⁾` is a state, every block channel is CPTP and every final
family `{E^i_{a|x}}_a` is a POVM. -/
def IsQT (P : FinProtocol n T) : Prop :=
  RealQT.IsDensity P.ρ0 ∧ (∀ t s, RealQT.IsCPTP (P.chan t s)) ∧ ∀ i x, RealQT.IsPOVM (P.eff i x)

/-- The state after the first `k` rounds, `Φ⁽ᵏ⁾ ∘ ⋯ ∘ Φ⁽¹⁾(ρ⁽⁰⁾)`, each round channel being the
Kronecker product of its block channels (Eqs. (143), (145)). -/
noncomputable def evolveC (P : FinProtocol n T) :
    (k : ℕ) → (hk : k < T + 1) →
      Matrix (∀ i, Fin (P.dim ⟨k, hk⟩ i)) (∀ i, Fin (P.dim ⟨k, hk⟩ i)) ℂ
  | 0, _ => P.ρ0
  | k + 1, hk =>
      RealQT.blockMap (P.part ⟨k, by omega⟩) (P.chan ⟨k, by omega⟩)
        (P.evolveC k (by omega))

/-- The final state `Φ⁽ᵀ⁾ ∘ ⋯ ∘ Φ⁽¹⁾(ρ⁽⁰⁾)` (Eq. (145)). -/
noncomputable def finalC (P : FinProtocol n T) :
    Matrix (∀ i, Fin (P.dim (Fin.last T) i)) (∀ i, Fin (P.dim (Fin.last T) i)) ℂ :=
  P.evolveC T (Nat.lt_succ_self T)

/-- The QT probability `p(a|x) = Re Tr[(⊗_i E^i_{a_i|x_i}) Φ⁽ᵀ⁾ ∘ ⋯ ∘ Φ⁽¹⁾(ρ⁽⁰⁾)]` (Eq. (144)). -/
noncomputable def qtProb (P : FinProtocol n T) (x : ∀ i, P.X i) (a : ∀ i, P.A i (x i)) : ℝ :=
  (kronPi (fun i => P.eff i (x i) (a i)) * P.finalC).trace.re

/-- The real state after the first `k` rounds of the real counterpart: real block channels
`ΦE(Φ⁽ᵗ⁾_{P_k})` recombined by the Kronecker product over the same partitions, starting from the
real state `σ0`. -/
noncomputable def evolveR (P : FinProtocol n T) (ΦE : RealQT.ChannelMapFamily)
    (σ0 : Matrix (∀ i, Fin 2 × Fin (P.dim 0 i)) (∀ i, Fin 2 × Fin (P.dim 0 i)) ℝ) :
    (k : ℕ) → (hk : k < T + 1) →
      Matrix (∀ i, Fin 2 × Fin (P.dim ⟨k, hk⟩ i)) (∀ i, Fin 2 × Fin (P.dim ⟨k, hk⟩ i)) ℝ
  | 0, _ => σ0
  | k + 1, hk =>
      RealQT.blockMap (κ' := fun i => Fin 2 × Fin (P.dim ⟨k + 1, hk⟩ i))
        (P.part ⟨k, by omega⟩)
        (fun s => ΦE {i // P.part ⟨k, by omega⟩ i = s}
          (fun i => Fin (P.dim ⟨k, by omega⟩ i.1)) (fun i => Fin (P.dim ⟨k + 1, hk⟩ i.1))
          (P.chan ⟨k, by omega⟩ s))
        (P.evolveR ΦE σ0 k (by omega))

/-- The final real state of the real counterpart. -/
noncomputable def finalR (P : FinProtocol n T) (ΦE : RealQT.ChannelMapFamily)
    (σ0 : Matrix (∀ i, Fin 2 × Fin (P.dim 0 i)) (∀ i, Fin 2 × Fin (P.dim 0 i)) ℝ) :
    Matrix (∀ i, Fin 2 × Fin (P.dim (Fin.last T) i))
      (∀ i, Fin 2 × Fin (P.dim (Fin.last T) i)) ℝ :=
  P.evolveR ΦE σ0 T (Nat.lt_succ_self T)

/-- The RQT probability `Tr[(⊗_i Ẽ^i_{a_i|x_i}) Φ̃⁽ᵀ⁾ ∘ ⋯ ∘ Φ̃⁽¹⁾(σ0)]` of the real counterpart
whose final effects are `ΦF(E^i_{a_i|x_i})`. -/
noncomputable def rqtProb (P : FinProtocol n T) (ΦE : RealQT.ChannelMapFamily)
    (ΦF : (κ : Type) → Matrix κ κ ℂ → Matrix (Fin 2 × κ) (Fin 2 × κ) ℝ)
    (σ0 : Matrix (∀ i, Fin 2 × Fin (P.dim 0 i)) (∀ i, Fin 2 × Fin (P.dim 0 i)) ℝ)
    (x : ∀ i, P.X i) (a : ∀ i, P.A i (x i)) : ℝ :=
  (kronPi (fun i => ΦF _ (P.eff i (x i) (a i))) *
    P.finalR ΦE σ0).trace

/-- Unitary representations `U⁽ᵗ⁾_i : G → U(d⁽ᵗ⁾_i)` of a group `G` on every local space of `P`. -/
abbrev LocalReps (P : FinProtocol n T) (G : Type*) [Group G] : Type _ :=
  (t : Fin (T + 1)) → (i : Fin n) → G →* Matrix.unitaryGroup (Fin (P.dim t i)) ℂ

/-- `P` is superselected by `G` with the on-site representations `U` (Definition 19,
Eqs. (148)–(149c)). -/
def IsSuperselected (P : FinProtocol n T) {G : Type*} [Group G] (U : P.LocalReps G) : Prop :=
  (∀ g, kronPi (fun i => (U 0 i g : Matrix _ _ ℂ)) * P.ρ0 *
      star (kronPi (fun i => (U 0 i g : Matrix _ _ ℂ))) = P.ρ0) ∧
  (∀ i x a g, (U (Fin.last T) i g : Matrix _ _ ℂ) * P.eff i x a *
      star (U (Fin.last T) i g : Matrix _ _ ℂ) = P.eff i x a) ∧
  ∀ t s g Y,
    P.chan t s (kronPi (fun i : {i // P.part t i = s} => (U t.castSucc i.1 g : Matrix _ _ ℂ)) * Y *
        star (kronPi (fun i : {i // P.part t i = s} => (U t.castSucc i.1 g : Matrix _ _ ℂ)))) =
      kronPi (fun i : {i // P.part t i = s} => (U t.succ i.1 g : Matrix _ _ ℂ)) * P.chan t s Y *
        star (kronPi (fun i : {i // P.part t i = s} => (U t.succ i.1 g : Matrix _ _ ℂ)))

end FinProtocol

end RealTsirelson


