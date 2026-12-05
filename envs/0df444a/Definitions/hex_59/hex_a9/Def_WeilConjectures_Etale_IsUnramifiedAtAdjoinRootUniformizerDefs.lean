-- Prove2me | Definitions.hex_59.hex_a9.Def_WeilConjectures_Etale_IsUnramifiedAtAdjoinRootUniformizerDefs
-- name    : WeilConjectures_Etale_IsUnramifiedAtAdjoinRootUniformizerDefs
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T15:13:42.569774+00:00
-- url     : https://prove2.me/theorems/59a9d83c-61e4-5ad4-aeac-2e0b68650a42
-- title:
--   The map $A[x]/(x^e-\pi)\to B[t]/(t^e-w)$, $x\mapsto\pi_Bt$
-- statement:
--   For an $A$-algebra $B$, $\pi\in A$, $\pi_B\in B$, $e\in\mathbb N$ and a unit $w\in B$ with $\pi=w\pi_B^e$ in $B$, `adjoinRootUniformizerMap π πB e w hw` is the ring map $A[x]/(x^e-\pi)\to B[t]/(t^e-w)$ extending $A\to B\to B[t]/(t^e-w)$ and sending $x$ to $\pi_Bt$.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 116.4 (tag 0BRM), Abhyankar's lemma, last paragraph of the proof, p. 344. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The map $A[x]/(x^e-\pi)\to B[t]/(t^e-w)$, $x\mapsto\pi_Bt$ -/

set_option autoImplicit false

open IsLocalRing Polynomial

namespace WeilConjectures.Etale

/-- The ring map `A[x]/(x^e - π) → B[t]/(t^e - w)` sending `x` to `π_B t`, given `π = w π_B^e` in `B`. -/
noncomputable def adjoinRootUniformizerMap
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (π : A) (πB : B) (e : ℕ) (w : Bˣ) (hw : algebraMap A B π = w * πB ^ e) :
    AdjoinRoot (X ^ e - C π) →+* AdjoinRoot (X ^ e - C (w : B)) :=
  AdjoinRoot.lift (algebraMap A (AdjoinRoot (X ^ e - C (w : B))))
    (AdjoinRoot.of _ πB * AdjoinRoot.root _) (by
      have hr : AdjoinRoot.root (X ^ e - C (w : B)) ^ e = AdjoinRoot.of _ (w : B) := by
        have := AdjoinRoot.eval₂_root (X ^ e - C (w : B))
        simpa [sub_eq_zero] using this
      simp only [eval₂_sub, eval₂_X_pow, eval₂_C, mul_pow, hr, ← map_pow, ← map_mul]
      rw [IsScalarTower.algebraMap_apply A B, hw, mul_comm]
      simp [AdjoinRoot.algebraMap_eq])

end WeilConjectures.Etale


