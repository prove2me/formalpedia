-- Prove2me | Definitions.hex_02.hex_9e.Def_WeilConjectures_ArtinApprox_FormalOrderSubstitution
-- name    : WeilConjectures_ArtinApprox_FormalOrderSubstitution
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T15:13:38.814259+00:00
-- url     : https://prove2.me/theorems/029e65b8-b197-5986-a010-d4162bce68f1
-- title:
--   Substitution and the $(x)$-adic order
-- statement:
--   For $f\in R[x\sqcup y]$ and $y,\hat y\in R[[x]]^m$: if $y_j-\hat y_j\in(x)^c$ for all $j$, then $f(x,y)-f(x,\hat y)\in(x)^c$ (and similarly for divisibility by any $a$); if moreover $f(x,\hat y)=0$ then $f(x,y)\in(x)^c$; and if $q(x,\hat y)$ has order $<c$ then $q(x,y)\neq0$.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.ArtinApprox.Formal.aeval_sub_aeval_mem` (imported as a statement).
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_27.hex_e8.Thm_WeilConjectures_ArtinApprox_Formal_aeval_sub_aeval_mem
import Definitions.hex_47.hex_13.Def_WeilConjectures_ArtinApprox_FormalOrder

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Substitution and the $(x)$-adic order -/

noncomputable section

namespace WeilConjectures.ArtinApprox.Formal

open MvPowerSeries

universe u v

section Taylor

variable {ι : Type*} {R : Type*} [CommRing R] {S : Type*} [CommRing S] [Algebra R S]

variable {n m : ℕ}

theorem aeval_sumElim_sub_mem_spanX_pow (f : MvPolynomial (Fin n ⊕ Fin m) R)
    {y ŷ : Fin m → MvPowerSeries (Fin n) R} {c : ℕ}
    (h : ∀ j, y j - ŷ j ∈ spanX (Fin n) R ^ c) :
    MvPolynomial.aeval (Sum.elim X y) f - MvPolynomial.aeval (Sum.elim X ŷ) f ∈
      spanX (Fin n) R ^ c :=
  aeval_sub_aeval_mem f _ fun v ↦ by
    cases v with
    | inl i => simp
    | inr j => simpa using h j

theorem aeval_sumElim_sub_mem_span_singleton (f : MvPolynomial (Fin n ⊕ Fin m) R)
    {y y' : Fin m → MvPowerSeries (Fin n) R} {a : MvPowerSeries (Fin n) R}
    (h : ∀ j, a ∣ y j - y' j) :
    a ∣ MvPolynomial.aeval (Sum.elim X y) f - MvPolynomial.aeval (Sum.elim X y') f := by
  rw [← Ideal.mem_span_singleton]
  exact aeval_sub_aeval_mem f _ fun v ↦ by
    cases v with
    | inl i => simp
    | inr j => simpa [Ideal.mem_span_singleton] using h j

theorem aeval_sumElim_mem_spanX_pow_of_eq_zero (f : MvPolynomial (Fin n ⊕ Fin m) R)
    {y ŷ : Fin m → MvPowerSeries (Fin n) R} {c : ℕ}
    (hŷ : MvPolynomial.aeval (Sum.elim X ŷ) f = 0) (h : ∀ j, y j - ŷ j ∈ spanX (Fin n) R ^ c) :
    MvPolynomial.aeval (Sum.elim X y) f ∈ spanX (Fin n) R ^ c := by
  simpa [hŷ] using aeval_sumElim_sub_mem_spanX_pow f h

theorem aeval_sumElim_ne_zero_of_sub_mem_spanX_pow (q : MvPolynomial (Fin n ⊕ Fin m) R)
    {y ŷ : Fin m → MvPowerSeries (Fin n) R} {c : ℕ}
    (hord : (MvPolynomial.aeval (Sum.elim X ŷ) q).order < c)
    (h : ∀ j, y j - ŷ j ∈ spanX (Fin n) R ^ c) :
    MvPolynomial.aeval (Sum.elim X y) q ≠ 0 :=
  ne_zero_of_sub_mem_spanX_pow (aeval_sumElim_sub_mem_spanX_pow q h) hord

end Taylor

end WeilConjectures.ArtinApprox.Formal


