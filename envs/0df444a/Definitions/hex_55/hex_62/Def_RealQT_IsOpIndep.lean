-- Prove2me | Definitions.hex_55.hex_62.Def_RealQT_IsOpIndep
-- name    : RealQT_IsOpIndep
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:24:18.782682+00:00
-- url     : https://prove2.me/theorems/556268a9-2e85-53bd-81bb-1dc05dfcbf2b
-- title:
--   Product-state and operational independence of sources
-- statement:
--   Let the subsystems be partitioned into blocks (the "parties" of Definition 2), and let joint outcome distributions be $p(a,b,\dots\mid x,y,\dots)=\operatorname{tr}[\rho\,(A_{a|x}\otimes B_{b|y}\otimes\cdots)]$ (eq. (6)). With respect to this partition, a state $\rho$ is
--
--   1. **product-state independent** if $\rho=\rho_A\otimes\rho_B\otimes\cdots$ with each $\rho_X$ a state of block $X$ (eq. (7));
--   2. **operationally independent** if for all local POVMs $\{A_{a|x}\}_a,\{B_{b|y}\}_b,\dots$ (any setting sets, finite outcome sets) there are conditional probability distributions $p(a|x),p(b|y),\dots$ with
--   $$
--   p(a,b,\dots\mid x,y,\dots)=p(a|x)\,p(b|y)\cdots\qquad\text{(eq. (8))}.
--   $$
--
--   Both notions are relative to the theory: in QT, states and POVMs are complex; in RQT they are real. Proposition 3 shows the two notions agree in QT but not in RQT, which is the crux of the paper.
--
--   **Formalization Note** The POVMs quantified over are those of the same theory as $\rho$ (complex for QT, real for RQT); probabilities are $\operatorname{Re}\operatorname{tr}[\cdot]$. The labelling of blocks need not be onto; an unused label is a trivial one-dimensional block and changes neither notion.
-- source:
--   Hoffreumon & Woods, Quantum theory based on real numbers cannot be experimentally falsified, arXiv:2603.19208v1, Definition 2 (eqs. (6)–(8)), p. 11 (PDF p. 11)

import Mathlib
import Definitions.hex_68.hex_98.Def_RealQT_blockKron
import Definitions.hex_ee.hex_70.Def_RealQT_IsDensity

open scoped Matrix ComplexOrder

namespace RealQT

/-!
# Product-state and operational independence of sources (Definition 2)

T. Hoffreumon and M. P. Woods, *Quantum theory based on real numbers cannot be experimentally
falsified*, arXiv:2603.19208v1, Definition 2 (eqs. (6)–(8)), p. 11.

Consider subsystems `Fin n` partitioned into blocks by `b : Fin n → Fin p` (the source's
"n-partition between parties A, B, …": the parties of Definition 2 are the blocks). Joint outcome
distributions are `p(a, b, … | x, y, …) = tr[ρ (A_{a|x} ⊗ B_{b|y} ⊗ ⋯)]` (6).

* `ρ` is **product-state independent** if `ρ = ρ_A ⊗ ρ_B ⊗ ⋯` with each `ρ_s` a state of block `s`
  (7).
* `ρ` is **operationally independent** if for all local POVMs `{A_{a|x}}_a, {B_{b|y}}_b, …` (any
  setting sets, finite outcome sets) there are conditional distributions `p(a|x), p(b|y), …` with
  `p(a, b, … | x, y, …) = p(a|x) p(b|y) ⋯` (8).

Both notions are relative to the theory: `𝕜 = ℂ` uses complex states and POVMs (QT), `𝕜 = ℝ` real
ones (RQT).

**Formalization Note.** `IsOpIndep 𝕜 b ρ` quantifies over all families of setting types `Xs s` and
finite outcome types `As s` and over all POVM families on the blocks of the same theory; the
probabilities are `Re tr[ρ ⊗_s F_s]` (for `𝕜 = ℝ`, `tr[ρ ⊗_s F_s]`). The labelling `b` need not be
onto; a label with no subsystem is a trivial (1-dimensional) block.
-/

variable {𝕜 : Type*} [RCLike 𝕜] {n p : ℕ} {κ : Fin n → Type*}
  [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]

/-- Product-state independence w.r.t. the partition `b` (Definition 2, eq. (7)). -/
def IsProductState (b : Fin n → Fin p) (ρ : Matrix (∀ i, κ i) (∀ i, κ i) 𝕜) : Prop :=
  ∃ σ : ∀ s, Matrix (BlockSpace κ b s) (BlockSpace κ b s) 𝕜,
    (∀ s, IsDensity (σ s)) ∧ ρ = blockKron b σ

/-- Operational independence w.r.t. the partition `b` (Definition 2, eq. (8)). -/
def IsOpIndep (b : Fin n → Fin p) (ρ : Matrix (∀ i, κ i) (∀ i, κ i) 𝕜) : Prop :=
  ∀ (Xs As : Fin p → Type) [∀ s, Fintype (As s)]
    (F : ∀ s, Xs s → As s → Matrix (BlockSpace κ b s) (BlockSpace κ b s) 𝕜),
    (∀ s x, IsPOVM (F s x)) →
    ∃ q : ∀ s, Xs s → As s → ℝ,
      (∀ s x a, 0 ≤ q s x a) ∧ (∀ s x, ∑ a, q s x a = 1) ∧
      ∀ (x : ∀ s, Xs s) (a : ∀ s, As s),
        RCLike.re (ρ * blockKron b (fun s => F s (x s) (a s))).trace = ∏ s, q s (x s) (a s)

end RealQT


