-- Prove2me | Definitions.hex_05.hex_27.Def_WeilConjectures_Etale_FormallyUnramifiedAdjoinRootPowTensorDefs
-- name    : WeilConjectures_Etale_FormallyUnramifiedAdjoinRootPowTensorDefs
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T21:02:41.922539+00:00
-- url     : https://prove2.me/theorems/05278442-d6d7-516e-9bc8-cd3c956ecb1e
-- title:
--   The map $A[x]/(x^e-\pi)\to A[y]/(y^{ed}-\pi)$, $x\mapsto y^d$
-- statement:
--   For a commutative ring $A$, $\pi\in A$ and $e,d\in\mathbb N$, `adjoinRootPowMap π e d` is the ring map $A[x]/(x^e-\pi)\to A[y]/(y^{ed}-\pi)$ over $A$ sending $x$ to $y^d$.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 116.4 (tag 0BRM), Abhyankar's lemma, last paragraph of the proof, p. 344. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_59.hex_a9.Def_WeilConjectures_Etale_IsUnramifiedAtAdjoinRootUniformizerDefs

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The map $A[x]/(x^e-\pi)\to A[y]/(y^{ed}-\pi)$, $x\mapsto y^d$ -/

set_option autoImplicit false

open IsLocalRing Polynomial TensorProduct

namespace WeilConjectures.Etale

/-- The ring map `A[x]/(x^e - π) → A[y]/(y^(e*d) - π)` over `A` sending `x` to `y^d`. -/
noncomputable def adjoinRootPowMap {A : Type*} [CommRing A] (π : A) (e d : ℕ) :
    AdjoinRoot (X ^ e - C π) →+* AdjoinRoot (X ^ (e * d) - C π) :=
  AdjoinRoot.lift (algebraMap A _) (AdjoinRoot.root _ ^ d) (by
    have hr : AdjoinRoot.root (X ^ (e * d) - C π) ^ (e * d) = AdjoinRoot.of _ π := by
      have := AdjoinRoot.eval₂_root (X ^ (e * d) - C π)
      simpa [sub_eq_zero] using this
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C, ← pow_mul, mul_comm d e, hr]
    simp [AdjoinRoot.algebraMap_eq])

end WeilConjectures.Etale


