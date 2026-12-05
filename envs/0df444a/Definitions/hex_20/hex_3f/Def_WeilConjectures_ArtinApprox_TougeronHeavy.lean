-- Prove2me | Definitions.hex_20.hex_3f.Def_WeilConjectures_ArtinApprox_TougeronHeavy
-- name    : WeilConjectures_ArtinApprox_TougeronHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T22:43:45.507488+00:00
-- url     : https://prove2.me/theorems/203f5ec8-328d-5d65-a7e4-0dc049e396a8
-- title:
--   Tougeron's lemma with parameters
-- statement:
--   Let $R$ be a henselian local $A$-algebra, $\mathfrak a\subseteq\mathfrak m_R$, $f_1,\dots,f_h\in A[x\sqcup y]$, a choice of $h$ columns among the $y$-variables, $x\in R^\iota$ and $y_0\in R^\sigma$, and $\delta$ the corresponding jacobian minor at $(x,y_0)$. If $f(x,y_0)\in\delta^2\mathfrak a$, there is $y$ with $f(x,y)=0$, $y-y_0\in\delta\mathfrak a$, and $y_j=y_{0,j}$ outside the chosen columns.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.ArtinApprox.Tougeron.tougeron` (imported as a statement).
-- source:
--   M. Artin, Algebraic approximation of structures over complete local rings, Publ. Math. IHÉS 36 (1969), 23–58, Lemmas 5.10 and 5.11 (Tougeron), pp. 47–48 (Numdam PDF pp. 26–27). G. Rond, Artin approximation, J. Singul. 17 (2018), arXiv:1506.04717, Proposition 3.2 (Tougeron implicit function theorem, henselian case), p. 35. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Theorems.hex_ac.hex_f8.Thm_WeilConjectures_ArtinApprox_Tougeron_tougeron
import Mathlib
import Definitions.hex_d4.hex_4e.Def_WeilConjectures_ArtinApprox_Tougeron

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Tougeron's lemma with parameters -/

noncomputable section

namespace WeilConjectures.ArtinApprox.Tougeron

open MvPolynomial IsLocalRing

universe u

theorem tougeron_param {A : Type*} [CommRing A] {R : Type u} [CommRing R] [HenselianLocalRing R]
    [Algebra A R] {ι σ : Type*} [Fintype σ] [DecidableEq σ] {h : ℕ}
    (f : Fin h → MvPolynomial (ι ⊕ σ) A) (col : Fin h → σ) (𝔞 : Ideal R)
    (h𝔞 : 𝔞 ≤ maximalIdeal R) (x : ι → R) (y₀ : σ → R)
    (hf : ∀ i, aeval (Sum.elim x y₀) (f i) ∈ Ideal.span
      {aeval (Sum.elim x y₀) (Matrix.of fun i k ↦ pderiv (Sum.inr (col k)) (f i)).det ^ 2} * 𝔞) :
    ∃ y : σ → R, (∀ i, aeval (Sum.elim x y) (f i) = 0) ∧
      (∀ j, y j - y₀ j ∈ Ideal.span
        {aeval (Sum.elim x y₀) (Matrix.of fun i k ↦ pderiv (Sum.inr (col k)) (f i)).det} * 𝔞) ∧
      ∀ j, j ∉ Set.range col → y j = y₀ j := by
  set F : Fin h → MvPolynomial σ R := fun i ↦ aeval (Sum.elim (fun t ↦ C (x t)) X) (f i) with hF
  have hδ : (Matrix.of fun i k ↦ eval y₀ (pderiv (col k) (F i))).det =
      aeval (Sum.elim x y₀) (Matrix.of fun i k ↦ pderiv (Sum.inr (col k)) (f i)).det := by
    rw [AlgHom.map_det]
    congr 1
    ext i k
    simp only [Matrix.of_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, hF]
    rw [pderiv_aeval_sumElim, eval_aeval_sumElim]
  obtain ⟨y, hy, hyy, hyc⟩ := tougeron F col 𝔞 h𝔞 y₀ (fun i ↦ by
    rw [hδ, hF]; simp only [eval_aeval_sumElim]; exact hf i)
  refine ⟨y, fun i ↦ ?_, fun j ↦ hδ ▸ hyy j, hyc⟩
  rw [← eval_aeval_sumElim]
  exact hy i

end WeilConjectures.ArtinApprox.Tougeron


