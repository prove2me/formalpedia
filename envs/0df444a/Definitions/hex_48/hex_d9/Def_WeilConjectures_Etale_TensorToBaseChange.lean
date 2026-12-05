-- Prove2me | Definitions.hex_48.hex_d9.Def_WeilConjectures_Etale_TensorToBaseChange
-- name    : WeilConjectures_Etale_TensorToBaseChange
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:19:39.187155+00:00
-- url     : https://prove2.me/theorems/48d91435-a0d4-558a-bbcd-976c9e213104
-- title:
--   The natural map $B\otimes_AO_1\to O_1\otimes_{A_1}B'$ in Abhyankar's lemma
-- statement:
--   Notation: for $\pi\in A$ and $e,d\ge1$, $A_1=A[x]/(x^e-\pi)$ and $O_1=A[y]/(y^{ed}-\pi)$, an $A_1$-algebra through $x\mapsto y^d$ (`adjoinRootPowMap`); for an $A$-algebra $B$ with $\pi=w\,\pi_B^e$ in $B$ ($w$ a unit), $B'=B[t]/(t^e-w)$, an $A_1$-algebra through $x\mapsto\pi_Bt$ (`adjoinRootUniformizerMap`).
--   - `tensorToBaseChange` is the $A$-algebra map $B\otimes_AO_1\to O_1\otimes_{A_1}B'$ sending $b\otimes o$ to $o\otimes b$, obtained from the universal property of the tensor product.
--   - The two auxiliary lemmas record that $A\to A_1\to O_1$ and $A\to A_1\to B'$ are scalar towers for these algebra structures, which makes both inclusions $A$-linear.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 116.4 (tag 0BRM), Abhyankar's lemma, last paragraph of the proof, p. 344. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_05.hex_27.Def_WeilConjectures_Etale_FormallyUnramifiedAdjoinRootPowTensorDefs

/-! # Definition of `WeilConjectures.Etale.tensorToBaseChange` (published as a definition, D328) -/

set_option autoImplicit false

section

set_option autoImplicit false

open Polynomial TensorProduct

namespace WeilConjectures.Etale

variable {A B : Type*}
  [CommRing A]
  [CommRing B]
  [Algebra A B]
  (π : A)
  (e d : ℕ)

/-- $A\to A_1\to O_1$ is a scalar tower -/
theorem isScalarTower_adjoinRootPowMap_aux :
    letI := (adjoinRootPowMap π e d).toAlgebra
    IsScalarTower A (AdjoinRoot (X ^ e - C π)) (AdjoinRoot (X ^ (e * d) - C π)) := by
  letI := (adjoinRootPowMap π e d).toAlgebra
  exact IsScalarTower.of_algebraMap_eq fun a => by
    show algebraMap A _ a = adjoinRootPowMap π e d (algebraMap A _ a)
    simp [adjoinRootPowMap, AdjoinRoot.algebraMap_eq]

end WeilConjectures.Etale

end

set_option autoImplicit false

section

set_option autoImplicit false

open Polynomial TensorProduct

namespace WeilConjectures.Etale

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  (π : A) (πB : B) (e d : ℕ) (w : Bˣ) (hw : algebraMap A B π = w * πB ^ e)

/-- $A\to A_1\to B'$ is a scalar tower -/
theorem isScalarTower_adjoinRootUniformizerMap_aux :
    letI := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
    IsScalarTower A (AdjoinRoot (X ^ e - C π)) (AdjoinRoot (X ^ e - C (w : B))) := by
  letI := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
  exact IsScalarTower.of_algebraMap_eq fun a => by
    show algebraMap A _ a = adjoinRootUniformizerMap π πB e w hw (algebraMap A _ a)
    simp [adjoinRootUniformizerMap, AdjoinRoot.algebraMap_eq]

end WeilConjectures.Etale

end

set_option autoImplicit false

section

set_option autoImplicit false

open Polynomial TensorProduct

namespace WeilConjectures.Etale

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  (π : A) (πB : B) (e d : ℕ) (w : Bˣ) (hw : algebraMap A B π = w * πB ^ e)

noncomputable def tensorToBaseChange :
    letI := (adjoinRootPowMap π e d).toAlgebra
    letI := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
    B ⊗[A] AdjoinRoot (X ^ (e * d) - C π) →ₐ[A]
      AdjoinRoot (X ^ (e * d) - C π) ⊗[AdjoinRoot (X ^ e - C π)] AdjoinRoot (X ^ e - C (w : B)) := by
  letI := (adjoinRootPowMap π e d).toAlgebra
  letI := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
  haveI := isScalarTower_adjoinRootPowMap_aux π e d
  haveI := isScalarTower_adjoinRootUniformizerMap_aux π πB e w hw
  exact Algebra.TensorProduct.lift
    (((Algebra.TensorProduct.includeRight (R := AdjoinRoot (X ^ e - C π))
        (A := AdjoinRoot (X ^ (e * d) - C π)) (B := AdjoinRoot (X ^ e - C (w : B)))).restrictScalars
          A).comp (IsScalarTower.toAlgHom A B (AdjoinRoot (X ^ e - C (w : B)))))
    ((Algebra.TensorProduct.includeLeft (R := AdjoinRoot (X ^ e - C π)) (S := A)
        (A := AdjoinRoot (X ^ (e * d) - C π)) (B := AdjoinRoot (X ^ e - C (w : B)))))
    (fun _ _ => Commute.all _ _)

end WeilConjectures.Etale

end


