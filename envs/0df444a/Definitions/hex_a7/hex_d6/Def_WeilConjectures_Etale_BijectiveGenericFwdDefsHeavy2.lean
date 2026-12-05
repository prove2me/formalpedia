-- Prove2me | Definitions.hex_a7.hex_d6.Def_WeilConjectures_Etale_BijectiveGenericFwdDefsHeavy2
-- name    : WeilConjectures_Etale_BijectiveGenericFwdDefsHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:49:58.009012+00:00
-- url     : https://prove2.me/theorems/a7d63994-54f9-596c-b782-d119cfc9ac54
-- title:
--   The map $R_1[1/\pi]\to S[1/\pi]$
-- statement:
--   Notation: for $\pi\in A$ and $e,d\ge1$, $A_1=A[x]/(x^e-\pi)$ and $O_1=A[y]/(y^{ed}-\pi)$, an $A_1$-algebra through $x\mapsto y^d$ (`adjoinRootPowMap`); for an $A$-algebra $B$ with $\pi=w\,\pi_B^e$ in $B$ ($w$ a unit), $B'=B[t]/(t^e-w)$, an $A_1$-algebra through $x\mapsto\pi_Bt$ (`adjoinRootUniformizerMap`); $R_1=B\otimes_AO_1$ and $S=O_1\otimes_{A_1}B'$. `genericFwd π πB e d w hw` is the ring map $R_1[1/\pi]\to S[1/\pi]$ induced on localizations by the $A$-algebra map $R_1\to S$, $b\otimes o\mapsto o\otimes b$ (`tensorToBaseChange`).
--
--   **Formalization Note.** This file is split from `WeilConjectures_Etale_BijectiveGenericFwdDefs`: its construction uses the separately published statement `WeilConjectures.Etale.tensorToBaseChange` (imported as a statement).
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 116.4 (tag 0BRM), Abhyankar's lemma, last paragraph of the proof, p. 344. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_48.hex_d9.Def_WeilConjectures_Etale_TensorToBaseChange
import Definitions.hex_ef.hex_7f.Def_WeilConjectures_Etale_BijectiveGenericFwdDefs

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The map $R_1[1/\pi]\to S[1/\pi]$ -/

set_option autoImplicit false

open Polynomial TensorProduct

namespace WeilConjectures.Etale

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  (π : A) (πB : B) (e d : ℕ) (w : Bˣ) (hw : algebraMap A B π = w * πB ^ e)

local notation "A₁" => AdjoinRoot (X ^ e - C π)
local notation "O₁" => AdjoinRoot (X ^ (e * d) - C π)
local notation "B'" => AdjoinRoot (X ^ e - C (w : B))
local notation "R₁" => B ⊗[A] O₁

/-- The ring map `R₁[1/π] → S[1/π]` induced by `tensorToBaseChange`. -/
noncomputable def genericFwd :
    letI := (adjoinRootPowMap π e d).toAlgebra
    letI := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
    Localization.Away (algebraMap A R₁ π) →+*
      Localization.Away (algebraMap A (O₁ ⊗[A₁] B') π) := by
  letI := (adjoinRootPowMap π e d).toAlgebra
  letI := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
  refine IsLocalization.map (M := Submonoid.powers (algebraMap A R₁ π))
    (T := Submonoid.powers (algebraMap A (O₁ ⊗[A₁] B') π)) _
    (WeilConjectures.Etale.tensorToBaseChange π πB e d w hw).toRingHom ?_
  rw [Submonoid.powers_le]
  exact ⟨1, (pow_one _).trans ((WeilConjectures.Etale.tensorToBaseChange π πB e d w hw).commutes π).symm⟩

end WeilConjectures.Etale


