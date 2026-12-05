-- Prove2me | Definitions.hex_44.hex_50.Def_WeilConjectures_Etale_HenselianIdemFiniteHeavy
-- name    : WeilConjectures_Etale_HenselianIdemFiniteHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T04:31:24.163831+00:00
-- url     : https://prove2.me/theorems/4450b7e7-387c-5f17-a178-facafb5a86c0
-- title:
--   Lifting approximate idempotents in a free algebra over a henselian pair
-- statement:
--   Let $(A,I)$ be a henselian pair and $C$ an $A$-algebra with a finite basis. Every $w\in C$ with $w^2-w\in IC$ is congruent modulo $IC$ to an idempotent of $C$ (`exists_isIdempotentElem_sub_mem_of_basis`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 11.6 (tag 09XI): characterizations of henselian pairs (lifting along étale maps, idempotents of finite and integral algebras, Gabber's criterion), p. 30. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1e.hex_0f.Def_WeilConjectures_Etale_HenselianIdemFreeHeavy
import Definitions.hex_1d.hex_c0.Def_WeilConjectures_Etale_HenselianIdemFinite

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Lifting approximate idempotents in a free algebra over a henselian pair -/

noncomputable section

open Polynomial TensorProduct

namespace WeilConjectures.Etale.HenselPair

universe u v

variable {A : Type u} [CommRing A]

section Free

variable {C : Type u} [CommRing C] [Algebra A C] {ι : Type} [Fintype ι]

theorem exists_isIdempotentElem_sub_mem_of_basis (b : Module.Basis ι A C) (I : Ideal A)
    [HenselianRing A I] {w : C} (hw : w * w - w ∈ I.map (algebraMap A C)) :
    ∃ ε : C, IsIdempotentElem ε ∧ ε - w ∈ I.map (algebraMap A C) := by
  let κ : C →ₐ[A] (A ⧸ I) ⊗[A] C := Algebra.TensorProduct.includeRight
  have hκ : IsIdempotentElem (κ w) := by
    have := includeRight_eq_zero_of_mem I hw
    rw [map_sub, map_mul, sub_eq_zero] at this
    exact this
  obtain ⟨ε, hε, hmap⟩ := exists_isIdempotentElem_tensor_lift b I hκ
  let L := Algebra.TensorProduct.lid A C
  have hcomm : ∀ t : A ⊗[A] C,
      Algebra.TensorProduct.map (Ideal.Quotient.mkₐ A I) (AlgHom.id A C) t = κ (L t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a c =>
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk, L,
        Algebra.TensorProduct.lid_tmul, κ, Algebra.TensorProduct.includeRight_apply]
      rw [TensorProduct.tmul_smul, Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      rfl
    | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
  refine ⟨L ε, hε.map L, mem_map_of_includeRight_eq_zero I ?_⟩
  rw [map_sub, ← hcomm, hmap, sub_self]

end Free

variable {B : Type v} [CommRing B] [Algebra A B]

end WeilConjectures.Etale.HenselPair


