-- Prove2me | Definitions.hex_ad.hex_45.Def_FaginSpectra_Hamilton
-- name    : FaginSpectra_Hamilton
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:35.759422+00:00
-- url     : https://prove2.me/theorems/ad45273d-bbab-5ae5-a46c-928b0b407e36
-- title:
--   Hamilton cycles in finite $\{Q\}$-structures; the classes of Theorems 18 and 19
-- statement:
--   A finite $\{Q\}$-structure $\langle A;G\rangle$ ($Q$ an ordinary binary predicate symbol, loops allowed) has a Hamilton cycle if its elements can be listed without repetition as $a_1,\dots,a_n$ with $\langle a_i,a_{i+1}\rangle\in G$ for $i<n$ and $\langle a_n,a_1\rangle\in G$ (for $n=1$ a loop). `hamClass` is $\{\mathfrak A\in\mathrm{Fin}(Q):\mathfrak A\text{ has a Hamilton cycle}\}$. `exactHitClass` is $\mathrm{Mod}_\omega\exists U\forall x\exists!y(Qxy\wedge Uy)$: the finite $\{Q\}$-structures having a subset $U$ of the universe such that every $x$ has exactly one $y\in U$ with $Qxy$.
--
--   **Formalization Note** `exactHitClass` is written semantically: an expansion by a unary predicate symbol $U$ is a subset of the universe, and the first-order condition is spelled out.
-- source:
--   Fagin 1974, SIAM-AMS Proc. 7, Cycle and Hamilton cycle (Section 1, PDF 4), pp. 45, 63-64 (PDF 4, 22-23)

import Definitions.hex_85.hex_88.Def_FaginSpectra_Logic

set_option autoImplicit false

/-!
# Hamilton cycles and the classes of Theorems 18 and 19 (Fagin 1974, pp. 45, 63–64)

PDF 4 (cycles, Hamilton cycles), PDF 22 (Theorem 18), PDF 23 (Theorem 19). `Q` is an ordinary
binary predicate symbol (not a graph symbol): `Fin(Q)` is the class of finite directed graphs
with loops allowed (`FinStr qType`).
-/

namespace FaginSpectra

open FirstOrder FirstOrder.Language Structure

/-- `𝔄 = ⟨A; G⟩ ∈ Fin(Q)` has a Hamilton cycle (p. 45): a cycle `⟨A; H⟩` with `H ⊆ G`, i.e. an
enumeration `a₁, …, aₙ` of all of `A` without repetition with `⟨aᵢ, aᵢ₊₁⟩ ∈ G` for `i < n` and
`⟨aₙ, a₁⟩ ∈ G` (for `n = 1` a loop `⟨a₁, a₁⟩ ∈ G`). -/
def HasHamiltonCycle (𝔄 : FinStr qType) : Prop :=
  ∃ e : Fin (Nat.card 𝔄.carrier) ≃ 𝔄.carrier,
    ∀ i, RelMap (L := qType.L) Qsym ![e i, e (finRotate _ i)]

/-- Theorem 18's class `A = {𝔄 ∈ Fin(Q) : 𝔄 has a Hamilton cycle}` (p. 63). -/
def hamClass : Set (FinStr qType) := {𝔄 | HasHamiltonCycle 𝔄}

/-- Theorem 19's class `A = Mod_ω ∃U ∀x ∃!y (Qxy ∧ Uy)` (p. 64), `U` a new unary predicate
symbol: an expansion of `𝔄` by `U` is a subset `U ⊆ |𝔄|`, so `A` is the class of finite
`{Q}`-structures admitting a subset `U` of the universe such that every `x` has exactly one
`y ∈ U` with `Qxy`. -/
def exactHitClass : Set (FinStr qType) :=
  {𝔄 | ∃ U : Set 𝔄.carrier, ∀ x : 𝔄.carrier,
    ∃! y : 𝔄.carrier, RelMap (L := qType.L) Qsym ![x, y] ∧ y ∈ U}

end FaginSpectra


