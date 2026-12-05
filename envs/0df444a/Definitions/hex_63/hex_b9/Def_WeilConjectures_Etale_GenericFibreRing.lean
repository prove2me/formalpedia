-- Prove2me | Definitions.hex_63.hex_b9.Def_WeilConjectures_Etale_GenericFibreRing
-- name    : WeilConjectures_Etale_GenericFibreRing
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T09:55:13.260436+00:00
-- url     : https://prove2.me/theorems/63b9455b-48a5-54cb-b157-d60da9da9738
-- title:
--   The generic fibre $S[1/\pi]$ of $S=O_1\otimes_{A_1}B[t]/(t^e-w)$
-- statement:
--   Notation: for $\pi\in A$ and $e,d\ge1$, $A_1=A[x]/(x^e-\pi)$ and $O_1=A[y]/(y^{ed}-\pi)$, an $A_1$-algebra through $x\mapsto y^d$ (`adjoinRootPowMap`); for an $A$-algebra $B$ with $\pi=w\,\pi_B^e$ in $B$ ($w$ a unit), $B'=B[t]/(t^e-w)$, an $A_1$-algebra through $x\mapsto\pi_Bt$ (`adjoinRootUniformizerMap`); $S=O_1\otimes_{A_1}B'$.
--
--   - `genericFibreRing π πB e d w hw` is the ring $S[1/\pi]$, the localization of $S$ at the powers of the image of $\pi$, with its commutative ring structure (`genericFibreRing.instCommRing`).
--   - `genericFibreLeft` is the ring map $O_1\to S[1/\pi]$, $o\mapsto o\otimes1$.
--   - `genericFibreRight` is the ring map $B\to S[1/\pi]$, $b\mapsto 1\otimes b$.
--
--   **Formalization Note.** These names let the statement `exists_ringEquiv_tensor_fractionRing_away_of_algebras` mention $S[1/\pi]$ without local algebra structures (`letI`) in its type.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 116.4 (tag 0BRM), Abhyankar's lemma, last paragraph of the proof, p. 344. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ef.hex_7f.Def_WeilConjectures_Etale_BijectiveGenericFwdDefs

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The generic fibre $S[1/\pi]$ of $S=O_1\otimes_{A_1}B[t]/(t^e-w)$ -/

set_option autoImplicit false

open Polynomial TensorProduct

namespace WeilConjectures.Etale

/-- The generic fibre `S[1/π]` of `S = O₁ ⊗_{A₁} B[t]/(t^e - w)`, where `O₁ = A[y]/(y^(e*d) - π)` and `A₁ = A[x]/(x^e - π)`. -/
noncomputable def genericFibreRing {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (π : A) (πB : B) (e d : ℕ) (w : Bˣ) (hw : algebraMap A B π = w * πB ^ e) : Type _ :=
  letI := (adjoinRootPowMap π e d).toAlgebra
  letI := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
  Localization.Away (algebraMap A (AdjoinRoot (X ^ (e * d) - C π) ⊗[AdjoinRoot (X ^ e - C π)]
    AdjoinRoot (X ^ e - C (w : B))) π)

/-- The ring structure of `S[1/π]`, that of the localization. -/
noncomputable instance genericFibreRing.instCommRing {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (π : A) (πB : B) (e d : ℕ) (w : Bˣ) (hw : algebraMap A B π = w * πB ^ e) :
    CommRing (genericFibreRing π πB e d w hw) := by
  unfold genericFibreRing; infer_instance

/-- The ring map `O₁ → S[1/π]`, `o ↦ o ⊗ 1`. -/
noncomputable def genericFibreLeft {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (π : A) (πB : B) (e d : ℕ) (w : Bˣ) (hw : algebraMap A B π = w * πB ^ e) :
    AdjoinRoot (X ^ (e * d) - C π) →+* genericFibreRing π πB e d w hw :=
  letI := (adjoinRootPowMap π e d).toAlgebra
  letI := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
  (algebraMap (AdjoinRoot (X ^ (e * d) - C π) ⊗[AdjoinRoot (X ^ e - C π)]
      AdjoinRoot (X ^ e - C (w : B)))
    (Localization.Away (algebraMap A (AdjoinRoot (X ^ (e * d) - C π) ⊗[AdjoinRoot (X ^ e - C π)]
      AdjoinRoot (X ^ e - C (w : B))) π))).comp
    (Algebra.TensorProduct.includeLeftRingHom : AdjoinRoot (X ^ (e * d) - C π) →+*
      AdjoinRoot (X ^ (e * d) - C π) ⊗[AdjoinRoot (X ^ e - C π)] AdjoinRoot (X ^ e - C (w : B)))

/-- The ring map `B → S[1/π]`, `b ↦ 1 ⊗ b`. -/
noncomputable def genericFibreRight {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (π : A) (πB : B) (e d : ℕ) (w : Bˣ) (hw : algebraMap A B π = w * πB ^ e) :
    B →+* genericFibreRing π πB e d w hw :=
  letI := (adjoinRootPowMap π e d).toAlgebra
  letI := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
  ((algebraMap (AdjoinRoot (X ^ (e * d) - C π) ⊗[AdjoinRoot (X ^ e - C π)]
      AdjoinRoot (X ^ e - C (w : B)))
    (Localization.Away (algebraMap A (AdjoinRoot (X ^ (e * d) - C π) ⊗[AdjoinRoot (X ^ e - C π)]
      AdjoinRoot (X ^ e - C (w : B))) π))).comp
    (Algebra.TensorProduct.includeRight.toRingHom : AdjoinRoot (X ^ e - C (w : B)) →+*
      AdjoinRoot (X ^ (e * d) - C π) ⊗[AdjoinRoot (X ^ e - C π)] AdjoinRoot (X ^ e - C (w : B)))).comp
    (AdjoinRoot.of (X ^ e - C (w : B)))

end WeilConjectures.Etale


