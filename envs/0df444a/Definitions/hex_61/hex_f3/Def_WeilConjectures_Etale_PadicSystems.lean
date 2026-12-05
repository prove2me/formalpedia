-- Prove2me | Definitions.hex_61.hex_f3.Def_WeilConjectures_Etale_PadicSystems
-- name    : WeilConjectures_Etale_PadicSystems
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T05:36:47.342808+00:00
-- url     : https://prove2.me/theorems/61f3f8b8-3cea-5298-996f-2e78cb9ef833
-- title:
--   Compatible families in $\prod_k\mathbb Z/\ell^k$ and their limits in $\mathbb Z_\ell$
-- statement:
--   Fix a prime $\ell$.
--
--   * The **ring of compatible families** is the subring of $\prod_{k\ge 0}\mathbb Z/\ell^k$ of families $(a_k)_k$ such that $a_{k+1}$ reduces to $a_k$ for every $k$; it is the inverse limit $\varprojlim_k\mathbb Z/\ell^k$. The $k$-th projection is a ring homomorphism to $\mathbb Z/\ell^k$, and these projections are compatible with the reduction maps $\mathbb Z/\ell^{k_2}\to\mathbb Z/\ell^{k_1}$ for $k_1\le k_2$.
--   * The universal property of $\mathbb Z_\ell$ gives a ring homomorphism from compatible families to $\mathbb Z_\ell$, characterised by
--   $$\big(a\bmod \ell^k\big)=a_k\qquad(k\ge 0).$$
--   * A family $(a_\nu)_{\nu\ge 0}$ with $a_\nu\in\mathbb Z/\ell^{\nu+1}$ and $a_{\nu+1}\equiv a_\nu \pmod{\ell^{\nu+1}}$ has an **$\ell$-adic limit** $a\in\mathbb Z_\ell$, the unique element with $a\equiv a_\nu\pmod{\ell^{\nu+1}}$ for all $\nu$.
--
--   These definitions are the elementary bookkeeping used to pass from coefficients $\mathbb Z/\ell^{\nu+1}$ to $\mathbb Z_\ell$.
--
--   **Formalization Note.** Families are indexed by the exponent shifted by one ($\nu\mapsto\mathbb Z/\ell^{\nu+1}$), matching the finite coefficient groups of the étale definitions; the component at $k=0$ of the associated compatible family is $0$ in the zero ring $\mathbb Z/\ell^0$.
-- source:
--   Standard: $\mathbb Z_\ell$ as the inverse limit of the rings $\mathbb Z/\ell^k$ (Mathlib: `PadicInt.lift`, `PadicInt.toZModPow`). It is the limit used in P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, « Rapport sur la formule des traces », 4.11, pp. 96–97. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Compatible families in $\prod_k\mathbb Z/\ell^k$ and their limits in $\mathbb Z_\ell$ -/

noncomputable section

namespace WeilConjectures.Etale

variable (ℓ : ℕ) [hℓ : Fact ℓ.Prime]

/-- The subring of `∀ k, ZMod (ℓ ^ k)` of compatible families: `a (k + 1)` reduces to `a k` for all `k`. -/
def compatSubring : Subring (∀ k : ℕ, ZMod (ℓ ^ k)) where
  carrier := {a | ∀ k, ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ k)) _ (a (k + 1)) = a k}
  mul_mem' {a b} ha hb k := by simp only [Pi.mul_apply, map_mul, ha k, hb k]
  one_mem' k := map_one _
  add_mem' {a b} ha hb k := by simp only [Pi.add_apply, map_add, ha k, hb k]
  zero_mem' k := by simp
  neg_mem' {a} ha k := by simp only [Pi.neg_apply, map_neg, ha k]

/-- The projection of a compatible family to its component in `ZMod (ℓ ^ k)`. -/
def compatProj (k : ℕ) : compatSubring ℓ →+* ZMod (ℓ ^ k) :=
  (Pi.evalRingHom _ k).comp (compatSubring ℓ).subtype

lemma compatProj_compat (k₁ k₂ : ℕ) (hk : k₁ ≤ k₂) :
    (ZMod.castHom (pow_dvd_pow ℓ hk) (ZMod (ℓ ^ k₁))).comp (compatProj ℓ k₂) = compatProj ℓ k₁ := by
  induction k₂, hk using Nat.le_induction with
  | base => ext a; simp [compatProj]
  | succ k₂ hk ih =>
    ext a
    have h := a.2 k₂
    have ih' := RingHom.congr_fun ih a
    simp only [RingHom.comp_apply, compatProj, Pi.evalRingHom_apply, Subring.coe_subtype] at h ih' ⊢
    rw [← ih', ← h, ← RingHom.comp_apply, ZMod.castHom_comp]

/-- The ring homomorphism from compatible families to `ℤ_[ℓ]` given by the universal property of the `ℓ`-adic integers. -/
def toPadic : compatSubring ℓ →+* ℤ_[ℓ] := PadicInt.lift (compatProj_compat ℓ)

lemma toZModPow_toPadic (k : ℕ) (a : compatSubring ℓ) :
    PadicInt.toZModPow k (toPadic ℓ a) = a.1 k :=
  RingHom.congr_fun (PadicInt.lift_spec (compatProj_compat ℓ) k) a

variable {ℓ}

/-- The reduction `ZMod (ℓ ^ (ν + 2)) →+* ZMod (ℓ ^ (ν + 1))`. -/
abbrev redZ (ν : ℕ) : ZMod (ℓ ^ (ν + 1 + 1)) →+* ZMod (ℓ ^ (ν + 1)) :=
  ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ (ν + 1))) _

/-- A family `a ν : ZMod (ℓ ^ (ν + 1))` compatible under `redZ`, as an element of `compatSubring ℓ`. -/
def toCompat (a : ∀ ν : ℕ, ZMod (ℓ ^ (ν + 1))) (ha : ∀ ν, redZ ν (a (ν + 1)) = a ν) :
    compatSubring ℓ :=
  ⟨fun k ↦ Nat.casesOn k 0 a, fun k ↦ by
    cases k with
    | zero =>
      have : Subsingleton (ZMod (ℓ ^ 0)) := by rw [pow_zero]; infer_instance
      exact Subsingleton.elim _ _
    | succ ν => exact ha ν⟩

/-- The `ℓ`-adic limit in `ℤ_[ℓ]` of a family `a ν : ZMod (ℓ ^ (ν + 1))` compatible under `redZ`. -/
def padicLimit (a : ∀ ν : ℕ, ZMod (ℓ ^ (ν + 1))) (ha : ∀ ν, redZ ν (a (ν + 1)) = a ν) : ℤ_[ℓ] :=
  toPadic ℓ (toCompat a ha)

lemma toZModPow_padicLimit (a : ∀ ν : ℕ, ZMod (ℓ ^ (ν + 1))) (ha : ∀ ν, redZ ν (a (ν + 1)) = a ν)
    (ν : ℕ) : PadicInt.toZModPow (ν + 1) (padicLimit a ha) = a ν :=
  toZModPow_toPadic ℓ (ν + 1) _

lemma redZ_toZModPow (ν : ℕ) (x : ℤ_[ℓ]) :
    redZ ν (PadicInt.toZModPow (ν + 1 + 1) x) = PadicInt.toZModPow (ν + 1) x :=
  PadicInt.cast_toZModPow _ _ (Nat.le_succ _) x

end WeilConjectures.Etale


