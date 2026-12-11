-- Prove2me | Definitions.hex_28.hex_97.Def_SqueezeSense_Meas
-- name    : SqueezeSense_Meas
-- status  : Definition
-- author  : @Senrui Chen
-- created : 2026-12-11T22:06:50.144218+00:00
-- url     : https://prove2.me/theorems/2897593b-f159-5bc2-80c1-d5fb94e579a1
-- title:
--   Measurable structure for the simplified access model ($\mathrm{FTree}$) of the SqueezeSense formalisation
-- statement:
--   The platform definitions of the SqueezeSense project model the *simplified access model* as a tree `FTree` whose branch maps are arbitrary functions (`coin`, `cond3`, `block`), and impose no measurability condition on them. The Gaussian protocols they simulate, by contrast, carry `GTree.Meas`, which is exactly what makes their success probabilities well defined as integrals.
--
--   This definition supplies the missing structure:
--
--   1. A measurable space on `List α` for every measurable `α`, obtained as the pushforward of the measurable structure of the countable disjoint union $\coprod_{n} (\mathbb{R}^{n})$, i.e. of $\Sigma\, n : \mathbb{N},\ (\mathrm{Fin}\, n \to \alpha)$, along `List.ofFn`. Equivalently: a set of lists is measurable iff its intersection with each length stratum is measurable as a set of $n$-tuples. In particular `List TOut` — the outcome space of a `block` node — becomes a measurable space, which it was not before (`TOut = E2 ⊕ List E2`).
--   2. The predicate `FTree.Meas v F`, the mirror of `GTree.Meas` for the simplified model: every branch is measurable, the answer map of every branch is measurable in the node outcome (`E2` for `coin`/`cond3`, `List TOut` for `block`), and the transcript density is measurable in the coefficient sequence, for every fixed transcript and starting block.
--
--   No theorem is proved here; this file only fixes the interface. It is the hypothesis under which the paper's Lemma 24 can be stated in the form in which its conclusion is actually used, namely that the density identity supplied by the simulation may be integrated over the law of the signal coefficients (Tonelli).
-- source:
--   arXiv:2609.38678v1, Appendix H and Lemma 24; the measurability requirement is that of `GTree.Meas` (Definition 11) transported to the simulated tree

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_b0.hex_c0.Def_SqueezeSense_GaussProtocol
import Definitions.hex_30.hex_56.Def_SqueezeSense_Protocols
import Definitions.hex_9e.hex_c9.Def_SqueezeSense_Simplified

/-!
# Measurable structure for the simplified access model of arXiv:2609.38678v1

The platform definition `Definitions.Def_SqueezeSense_Simplified` introduces the simplified access
model as a tree type `FTree` whose branch maps (`coin`, `cond3`, `block`) are arbitrary functions.
For the passage from a Gaussian protocol to a simplified-model protocol (Lemma 24) to be usable —
in particular for the Fubini/Tonelli step that integrates the density identity over the law of the
signal coefficients — the simulated tree must be *measurable*.  `GTree` carries this information in
`GTree.Meas`; `FTree` does not.

This file supplies the missing measurable structure:

* `MeasurableSpace (List α)` for every measurable `α`, induced by the length–coordinate
  decomposition `List α ≃ Σ n, (Fin n → α)` (the measurable structure of a countable disjoint
  union of product spaces);
* `FTree.Meas v F`, the mirror of `GTree.Meas` for the simplified model.

Nothing here is proved about Gaussian protocols; the file only fixes the interface, so that
Lemma 24 can be stated in the form in which its conclusion is actually used.
-/

namespace SqueezeSense

open MeasureTheory

/-- Measurable structure on `List α`: the pushforward of the measurable structure of the
countable disjoint union `Σ n, (Fin n → α)` along `List.ofFn`. -/
noncomputable instance listMeasurableSpace (α : Type) [MeasurableSpace α] :
    MeasurableSpace (List α) :=
  MeasurableSpace.map (fun x : Σ n : ℕ, (Fin n → α) => List.ofFn x.2) inferInstance

/-- The list of length `n` is measurable as a map on the `n`-th stratum. -/
theorem measurable_ofFn {α : Type} [MeasurableSpace α] :
    Measurable (fun x : Σ n : ℕ, (Fin n → α) => List.ofFn x.2) :=
  measurable_iff_le_map.mpr le_rfl

namespace FTree

variable {T : ℕ} {α : Type}

/-- Measurability of a simplified-model tree: the mirror of `GTree.Meas`.  Every branch is
measurable, the answer map of every branch is measurable in the node outcome, and the transcript
density is measurable in the coefficient sequence. -/
noncomputable def Meas (v : ℝ) : FTree T α → Prop
  | .stop _ => True
  | .coin next =>
      (∀ y, Meas v (next y)) ∧
      (∀ (g : α → ENNReal) (l : List FOut), Measurable fun y : E2 => ((next y).ans l).elim 0 g) ∧
      (∀ (y : E2) (k : ℕ) (l : List FOut), Measurable fun m : ℕ → ℝ => (next y).dens v m k l)
  | .cond3 τ a b next =>
      (∀ y, Meas v (next y)) ∧
      (∀ (g : α → ENNReal) (l : List FOut), Measurable fun y : E2 => ((next y).ans l).elim 0 g) ∧
      (∀ (y : E2) (k : ℕ) (l : List FOut), Measurable fun m : ℕ → ℝ => (next y).dens v m k l)
  | .block B next =>
      (∀ ys, Meas v (next ys)) ∧
      (∀ (g : α → ENNReal) (l : List FOut), Measurable fun ys : List TOut => ((next ys).ans l).elim 0 g) ∧
      (∀ (ys : List TOut) (k : ℕ) (l : List FOut), Measurable fun m : ℕ → ℝ => (next ys).dens v m k l)

end FTree

end SqueezeSense


