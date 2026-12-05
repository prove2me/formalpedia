-- Prove2me | Definitions.hex_ef.hex_7f.Def_WeilConjectures_Etale_BijectiveGenericFwdDefs
-- name    : WeilConjectures_Etale_BijectiveGenericFwdDefs
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T22:09:34.329074+00:00
-- url     : https://prove2.me/theorems/ef7fd536-972b-5c87-b8f9-5a848afe4e7b
-- title:
--   Maps from $B'$ and $O_1$ to $R_1[1/\pi]$
-- statement:
--   Notation: for $\pi\in A$ and $e,d\ge1$, $A_1=A[x]/(x^e-\pi)$ and $O_1=A[y]/(y^{ed}-\pi)$, an $A_1$-algebra through $x\mapsto y^d$ (`adjoinRootPowMap`); for an $A$-algebra $B$ with $\pi=w\,\pi_B^e$ in $B$ ($w$ a unit), $B'=B[t]/(t^e-w)$, an $A_1$-algebra through $x\mapsto\pi_Bt$ (`adjoinRootUniformizerMap`); $R_1=B\otimes_AO_1$ and $S=O_1\otimes_{A_1}B'$. Given that $\pi_B$ is invertible in $R_1[1/\pi]$ (hypothesis `hπB`):
--
--   - `genericInvB' hπB`: the ring map $B'\to R_1[1/\pi]$ extending $B\to R_1$ and sending $t$ to $(1\otimes y^d)\,\pi_B^{-1}$ (which satisfies $t^e=w$);
--   - `genericInvO₁`: the ring map $O_1\to R_1[1/\pi]$, $o\mapsto 1\otimes o$.
--
--   **Formalization Note.** The file also contains two private lemmas: $y^n=c$ in $A[y]/(y^n-c)$, and $(Y\,P^{-1})^n=G$ when $Y^n=G\,P^n$ with $P$ a unit.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 116.4 (tag 0BRM), Abhyankar's lemma, last paragraph of the proof, p. 344. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_05.hex_27.Def_WeilConjectures_Etale_FormallyUnramifiedAdjoinRootPowTensorDefs

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Maps from $B'$ and $O_1$ to $R_1[1/\pi]$ -/

set_option autoImplicit false

open Polynomial TensorProduct

namespace WeilConjectures.Etale

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  (π : A) (πB : B) (e d : ℕ) (w : Bˣ) (hw : algebraMap A B π = w * πB ^ e)

local notation "O₁" => AdjoinRoot (X ^ (e * d) - C π)
local notation "B'" => AdjoinRoot (X ^ e - C (w : B))
local notation "R₁" => B ⊗[A] O₁

private lemma root_pow_eq'' {R : Type*} [CommRing R] (n : ℕ) (c : R) :
    AdjoinRoot.root (X ^ n - C c) ^ n = AdjoinRoot.of _ c := by
  have := AdjoinRoot.eval₂_root (X ^ n - C c)
  simpa [sub_eq_zero] using this

private lemma pow_mul_inv_unit {T : Type*} [CommRing T] (n : ℕ) (Y G P : T) (hP : IsUnit P)
    (h : Y ^ n = G * P ^ n) : (Y * ((hP.unit⁻¹ : Tˣ) : T)) ^ n = G := by
  have hu : P * ((hP.unit⁻¹ : Tˣ) : T) = 1 := by
    have := hP.unit.mul_inv
    rwa [hP.unit_spec] at this
  rw [mul_pow, h, mul_assoc, ← mul_pow, hu, one_pow, mul_one]

set_option maxHeartbeats 500000 in

/-- The ring map `B' → R₁[1/π]` sending `t` to `(1 ⊗ y^d) π_B⁻¹`, given that `π_B` is invertible there. -/
noncomputable def genericInvB' (hπB : IsUnit (algebraMap R₁ (Localization.Away (algebraMap A R₁ π))
      ((algebraMap B R₁) πB))) :
    B' →+* Localization.Away (algebraMap A R₁ π) :=
  AdjoinRoot.lift ((algebraMap R₁ _).comp (algebraMap B R₁))
    (algebraMap R₁ (Localization.Away (algebraMap A R₁ π))
      (Algebra.TensorProduct.includeRight (R := A) (A := B) (AdjoinRoot.root _ ^ d)) *
        ((hπB.unit⁻¹ : (Localization.Away (algebraMap A R₁ π))ˣ) :
          Localization.Away (algebraMap A R₁ π))) (by
    set T := Localization.Away (algebraMap A R₁ π)
    have hinc : (Algebra.TensorProduct.includeRight (R := A) (A := B)
        (AdjoinRoot.of (X ^ (e * d) - C π) π) : R₁) = algebraMap B R₁ (algebraMap A B π) := by
      rw [← IsScalarTower.algebraMap_apply A B R₁]
      exact Algebra.TensorProduct.includeRight.commutes π
    have hY : (algebraMap R₁ T (Algebra.TensorProduct.includeRight (R := A) (A := B)
          (AdjoinRoot.root (X ^ (e * d) - C π) ^ d))) ^ e =
        algebraMap R₁ T (algebraMap B R₁ (w : B)) *
          (algebraMap R₁ T (algebraMap B R₁ πB)) ^ e := by
      rw [← map_pow, ← map_pow, ← pow_mul, mul_comm d e, root_pow_eq'', hinc, hw, map_mul,
        map_pow, map_mul, map_pow]
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero, RingHom.comp_apply]
    exact pow_mul_inv_unit e _ _ _ hπB hY)

/-- The ring map `O₁ → R₁[1/π]`, `o ↦ 1 ⊗ o`. -/
noncomputable def genericInvO₁ : O₁ →+* Localization.Away (algebraMap A R₁ π) :=
  (algebraMap R₁ _).comp (Algebra.TensorProduct.includeRight (R := A) (A := B)).toRingHom

end WeilConjectures.Etale


