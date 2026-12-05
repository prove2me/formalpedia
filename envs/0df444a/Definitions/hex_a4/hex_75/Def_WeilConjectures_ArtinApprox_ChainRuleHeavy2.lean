-- Prove2me | Definitions.hex_a4.hex_75.Def_WeilConjectures_ArtinApprox_ChainRuleHeavy2
-- name    : WeilConjectures_ArtinApprox_ChainRuleHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T22:48:46.953233+00:00
-- url     : https://prove2.me/theorems/a4757e39-7155-55f5-8cce-a5caea2dfe86
-- title:
--   Jacobian data for a formal solution
-- statement:
--   For $\hat y\in K[[x]]^\tau$, the file proves the existence of $h$, polynomials $f_1,\dots,f_h$ vanishing at $(x,\hat y)$, an injective choice of $h$ columns among the $y$-variables whose jacobian minor is nonzero at $(x,\hat y)$, and $q$ with $q(x,\hat y)\neq0$ such that $q\,g$ lies in the ideal $(f_1,\dots,f_h)$ for every $g$ vanishing at $(x,\hat y)$.
--
--   **Formalization Note.** This file uses the separately published statements `WeilConjectures.ArtinApprox.Jacobian.exists_jacobian_minor` and `WeilConjectures.ArtinApprox.Sep.formallySmooth_residueField_ker_aeval` (imported as statements).
-- source:
--   M. Artin, Algebraic approximation of structures over complete local rings, Publ. Math. IHÉS 36 (1969), 23–58, Lemma 5.9 and the reductions (5.6)–(5.9), pp. 46–47 (Numdam PDF pp. 25–26). G. Rond, Artin approximation, J. Singul. 17 (2018), arXiv:1506.04717, Remark 2.7 ii), p. 20. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_f5.hex_73.Thm_WeilConjectures_ArtinApprox_Jacobian_exists_jacobian_minor
import Theorems.hex_15.hex_d8.Thm_WeilConjectures_ArtinApprox_Sep_formallySmooth_residueField_ker_aeval
import Definitions.hex_d1.hex_f7.Def_WeilConjectures_ArtinApprox_ChainRuleHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Jacobian data for a formal solution -/

noncomputable section

namespace WeilConjectures.ArtinApprox.ChainRule

open WeilConjectures.ArtinApprox.Jacobian

open MvPolynomial

section Data

variable {K : Type*} [Field K] {σ τ : Type*} [Fintype σ] [Fintype τ]

attribute [local instance] isDomain_mvPowerSeries

theorem exists_jacobian_data (ŷ : τ → MvPowerSeries σ K) :
    ∃ (h : ℕ) (f : Fin h → MvPolynomial (σ ⊕ τ) K) (e : Fin h → τ)
      (q : MvPolynomial (σ ⊕ τ) K),
      (∀ i, aeval (Sum.elim MvPowerSeries.X ŷ) (f i) = 0) ∧ Function.Injective e ∧
      aeval (Sum.elim MvPowerSeries.X ŷ)
        (Matrix.of fun i j ↦ pderiv (Sum.inr (e j)) (f i)).det ≠ 0 ∧
      aeval (Sum.elim MvPowerSeries.X ŷ) q ≠ 0 ∧
      ∀ g, aeval (Sum.elim MvPowerSeries.X ŷ) g = 0 → q * g ∈ Ideal.span (Set.range f) := by
  have := isPrime_ker_aeval_sumElim (K := K) ŷ
  have := Sep.formallySmooth_residueField_ker_aeval (K := K) ŷ
  obtain ⟨h, f, e, hfI, -, -, -, hdet, q, hq, hqI⟩ :=
    exists_jacobian_minor (RingHom.ker (aeval (R := K) (Sum.elim MvPowerSeries.X ŷ)))
  have hf : ∀ i, aeval (Sum.elim MvPowerSeries.X ŷ) (f i) = 0 := fun i ↦ hfI i
  obtain ⟨e', he', hdet'⟩ := exists_injective_det_pderiv_inr_ne_zero ŷ f hf e hdet
  exact ⟨h, f, e', q, hf, he', hdet', hq, fun g hg ↦ hqI g hg⟩

end Data

end WeilConjectures.ArtinApprox.ChainRule


