-- Prove2me | Definitions.hex_d1.hex_f7.Def_WeilConjectures_ArtinApprox_ChainRuleHeavy1
-- name    : WeilConjectures_ArtinApprox_ChainRuleHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T22:44:22.773388+00:00
-- url     : https://prove2.me/theorems/d1f7aa9e-2310-4954-a5b0-67ad53ac1e13
-- title:
--   A nonzero jacobian minor can be taken in the $y$-variables
-- statement:
--   Let $\hat y\in K[[x]]^\tau$ and $f_1,\dots,f_h\in K[x\sqcup y]$ with $f_i(x,\hat y)=0$. If some $h\times h$ minor of the jacobian matrix (columns among all variables) is nonzero at $(x,\hat y)$, then there is an injective choice of $h$ columns among the $y$-variables whose minor is nonzero at $(x,\hat y)$.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.ArtinApprox.ChainRule.linearIndependent_jacobian_inr` (imported as a statement).
-- source:
--   M. Artin, Algebraic approximation of structures over complete local rings, Publ. Math. IHÉS 36 (1969), 23–58, Lemma 5.9 and the reductions (5.6)–(5.9), pp. 46–47 (Numdam PDF pp. 25–26). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_cf.hex_47.Thm_WeilConjectures_ArtinApprox_ChainRule_linearIndependent_jacobian_inr

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A nonzero jacobian minor can be taken in the $y$-variables -/

noncomputable section

namespace WeilConjectures.ArtinApprox.ChainRule

open WeilConjectures.ArtinApprox.Jacobian

open MvPolynomial

section Rank

variable {K : Type*} [Field K] {σ τ : Type*} [Fintype σ] [Fintype τ]

attribute [local instance] isDomain_mvPowerSeries

theorem exists_injective_det_pderiv_inr_ne_zero (ŷ : τ → MvPowerSeries σ K) {h : ℕ}
    (f : Fin h → MvPolynomial (σ ⊕ τ) K)
    (hf : ∀ i, aeval (Sum.elim MvPowerSeries.X ŷ) (f i) = 0) (e : Fin h → σ ⊕ τ)
    (he : aeval (Sum.elim MvPowerSeries.X ŷ) (Matrix.of fun i j ↦ pderiv (e j) (f i)).det ≠ 0) :
    ∃ e' : Fin h → τ, Function.Injective e' ∧
      aeval (Sum.elim MvPowerSeries.X ŷ)
        (Matrix.of fun i j ↦ pderiv (Sum.inr (e' j)) (f i)).det ≠ 0 := by
  obtain ⟨e', he', hdet⟩ := LinearIndependent.exists_det_submatrix_ne_zero _
    (linearIndependent_jacobian_inr ŷ f hf e he)
  refine ⟨e', he', fun h0 ↦ hdet ?_⟩
  rw [← Matrix.det_transpose]
  let φ : MvPolynomial (σ ⊕ τ) K →+* FractionRing (MvPowerSeries σ K) :=
    (algebraMap (MvPowerSeries σ K) _).comp (aeval (Sum.elim MvPowerSeries.X ŷ)).toRingHom
  have : Matrix.transpose (Matrix.of fun l j ↦
      algebraMap (MvPowerSeries σ K) (FractionRing (MvPowerSeries σ K))
        (aeval (Sum.elim MvPowerSeries.X ŷ) (pderiv (Sum.inr (e' l)) (f j)))) =
      φ.mapMatrix (Matrix.of fun i j ↦ pderiv (Sum.inr (e' j)) (f i)) := by
    ext i j; rfl
  rw [this, ← RingHom.map_det]
  change algebraMap _ _ (aeval (Sum.elim MvPowerSeries.X ŷ) _) = 0
  rw [h0, map_zero]

end Rank

end WeilConjectures.ArtinApprox.ChainRule


