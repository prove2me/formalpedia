-- Prove2me | Definitions.hex_22.hex_d4.Def_WeilConjectures_Etale_BijectiveGenericFwdDefsHeavy1
-- name    : WeilConjectures_Etale_BijectiveGenericFwdDefsHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T03:36:37.876619+00:00
-- url     : https://prove2.me/theorems/22d4024e-a1f6-5f77-afe3-c0ba7951fd7c
-- title:
--   The map $O_1\otimes_{A_1}B'\to R_1[1/\pi]$
-- statement:
--   Notation: for $\pi\in A$ and $e,d\ge1$, $A_1=A[x]/(x^e-\pi)$ and $O_1=A[y]/(y^{ed}-\pi)$, an $A_1$-algebra through $x\mapsto y^d$ (`adjoinRootPowMap`); for an $A$-algebra $B$ with $\pi=w\,\pi_B^e$ in $B$ ($w$ a unit), $B'=B[t]/(t^e-w)$, an $A_1$-algebra through $x\mapsto\pi_Bt$ (`adjoinRootUniformizerMap`); $R_1=B\otimes_AO_1$ and $S=O_1\otimes_{A_1}B'$. Given that $\pi_B$ is invertible in $R_1[1/\pi]$, `genericInvS hπB` is the ring map $S=O_1\otimes_{A_1}B'\to R_1[1/\pi]$ induced by `genericInvO₁` and `genericInvB'` (which agree on $A_1$).
--
--   **Formalization Note.** This file is split from `WeilConjectures_Etale_BijectiveGenericFwdDefs`: its construction uses the separately published statement `WeilConjectures.Etale.genericInv_compat` (imported as a statement).
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 116.4 (tag 0BRM), Abhyankar's lemma, last paragraph of the proof, p. 344. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_a1.hex_9f.Thm_WeilConjectures_Etale_genericInv_compat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The map $O_1\otimes_{A_1}B'\to R_1[1/\pi]$ -/

set_option autoImplicit false

open Polynomial TensorProduct

namespace WeilConjectures.Etale

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  (π : A) (πB : B) (e d : ℕ) (w : Bˣ) (hw : algebraMap A B π = w * πB ^ e)

local notation "A₁" => AdjoinRoot (X ^ e - C π)
local notation "O₁" => AdjoinRoot (X ^ (e * d) - C π)
local notation "B'" => AdjoinRoot (X ^ e - C (w : B))
local notation "R₁" => B ⊗[A] O₁

/-- The ring map `O₁ ⊗[A₁] B' → R₁[1/π]` induced by `genericInvO₁` and `genericInvB'`. -/
noncomputable def genericInvS (hπB : IsUnit (algebraMap R₁ (Localization.Away (algebraMap A R₁ π))
      ((algebraMap B R₁) πB))) :
    letI := (adjoinRootPowMap π e d).toAlgebra
    letI := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
    O₁ ⊗[A₁] B' →+* Localization.Away (algebraMap A R₁ π) := by
  letI := (adjoinRootPowMap π e d).toAlgebra
  letI := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
  letI : Algebra A₁ (Localization.Away (algebraMap A R₁ π)) :=
    ((genericInvO₁ π e d).comp (adjoinRootPowMap π e d)).toAlgebra
  let f : O₁ →ₐ[A₁] Localization.Away (algebraMap A R₁ π) :=
    { genericInvO₁ π e d with commutes' := fun _ => rfl }
  let g : B' →ₐ[A₁] Localization.Away (algebraMap A R₁ π) :=
    { genericInvB' π πB e d w hw hπB with
      commutes' := fun r => (RingHom.congr_fun (genericInv_compat π πB e d w hw hπB) r).symm }
  exact (Algebra.TensorProduct.lift f g fun _ _ => Commute.all _ _).toRingHom

end WeilConjectures.Etale


