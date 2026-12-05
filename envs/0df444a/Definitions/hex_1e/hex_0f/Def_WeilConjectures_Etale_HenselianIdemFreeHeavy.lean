-- Prove2me | Definitions.hex_1e.hex_0f.Def_WeilConjectures_Etale_HenselianIdemFreeHeavy
-- name    : WeilConjectures_Etale_HenselianIdemFreeHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T04:29:15.725205+00:00
-- url     : https://prove2.me/theorems/1e0f423b-3cb5-53e1-8bc9-3ffa0219115b
-- title:
--   Idempotents of $A/I\otimes_AC$ lift to $C$ over a henselian pair
-- statement:
--   Let $(A,I)$ be a henselian pair and $C$ an $A$-algebra with a finite basis. Every idempotent of $A/I\otimes_AC$ is the image of an idempotent of $A\otimes_AC$ (`exists_isIdempotentElem_tensor_lift`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 11.6 (tag 09XI): characterizations of henselian pairs (lifting along étale maps, idempotents of finite and integral algebras, Gabber's criterion), p. 30. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.JacobsonSpace
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.QuasiFinite
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.IntegralClosure.Algebra.Ideal
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.TensorProduct.Quotient
import Definitions.hex_17.hex_f1.Def_FiniteFields_Etale_HenselianEtaleEquivalence_EquivalenceHeavy2
import Definitions.hex_26.hex_99.Def_WeilConjectures_Etale_HenselianIdemFree

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Idempotents of $A/I\otimes_AC$ lift to $C$ over a henselian pair -/

noncomputable section

open Polynomial TensorProduct

namespace WeilConjectures.Etale.HenselPair

universe u v w

variable {A : Type u} [CommRing A] {C : Type v} [CommRing C] [Algebra A C]
  {ι : Type} [Fintype ι] (b : Module.Basis ι A C)

include b in

theorem exists_isIdempotentElem_tensor_lift (I : Ideal A) [HenselianRing A I]
    {εb : (A ⧸ I) ⊗[A] C} (hεb : IsIdempotentElem εb) :
    ∃ ε : A ⊗[A] C, IsIdempotentElem ε ∧
      Algebra.TensorProduct.map (Ideal.Quotient.mkₐ A I) (AlgHom.id A C) ε = εb := by
  let ψb := (homIdem b (A ⧸ I)).symm ⟨εb, hεb⟩
  let τ := (WeilConjectures.Etale.henselianEtaleHomEquiv I (B := IdemAlg b)).symm ψb
  have hτ : (Ideal.Quotient.mkₐ A I).comp τ = ψb :=
    (WeilConjectures.Etale.henselianEtaleHomEquiv I (B := IdemAlg b)).apply_symm_apply ψb
  refine ⟨homIdem b A τ, (homIdem b A τ).2, ?_⟩
  rw [← homIdem_naturality, hτ, Equiv.apply_symm_apply]

end WeilConjectures.Etale.HenselPair


