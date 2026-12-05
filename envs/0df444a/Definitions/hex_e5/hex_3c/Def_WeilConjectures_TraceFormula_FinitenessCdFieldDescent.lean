-- Prove2me | Definitions.hex_e5.hex_3c.Def_WeilConjectures_TraceFormula_FinitenessCdFieldDescent
-- name    : WeilConjectures_TraceFormula_FinitenessCdFieldDescent
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:06:16.933408+00:00
-- url     : https://prove2.me/theorems/e53cc7d9-c444-5b1c-974e-9d260e900e76
-- title:
--   Galois covers in the small étale site of a field
-- statement:
--   For finite separable $K\subset A\subset B$: $\operatorname{Spec}B\to\operatorname{Spec}A$ is surjective and a covering in the étale topology; for $B/A$ Galois, `autHom` sends the identity to the identity and the Čech sheets are given by partial products of automorphisms (`sheet_proj`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_5a.hex_ee.Def_WeilConjectures_Etale_TsenEtale

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Galois covers in the small étale site of a field -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.GaloisCech

set_option backward.isDefEq.respectTransparency.types false

variable (K : Type) [Field K] (A B : Type) [Field A] [Field B] [Algebra K A] [Algebra K B]
  [Algebra A B] [IsScalarTower K A B] [FiniteDimensional K A] [FiniteDimensional K B]
  [Algebra.IsSeparable K A] [Algebra.IsSeparable K B]

omit [FiniteDimensional K A] [FiniteDimensional K B] [Algebra.IsSeparable K A]
  [Algebra.IsSeparable K B] in
lemma surjective_specMap_algebraMap :
    Function.Surjective (Spec.map (CommRingCat.ofHom (algebraMap A B))) := by
  intro x
  refine ⟨⟨⊥, Ideal.isPrime_bot⟩, ?_⟩
  exact Subsingleton.elim (α := Spec (CommRingCat.of A)) _ _

lemma ofArrows_etaleHom_mem :
    Sieve.ofArrows (fun _ : PUnit.{1} ↦ etaleObj K B) (fun _ ↦ etaleHom K A B) ∈
      Scheme.smallEtaleTopology (SpecK K) (etaleObj K A) := by
  refine (Scheme.ofArrows_mem_smallEtaleTopology_iff _).2 ?_
  refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 ⟨⟨⟩, ?_⟩
  exact surjective_specMap_algebraMap A B x

variable [FiniteDimensional A B] [IsGalois A B]

omit [FiniteDimensional K A] [Algebra.IsSeparable K A] [FiniteDimensional A B] [IsGalois A B] in
lemma autHom_one : autHom K A B 1 = 𝟙 _ := by
  apply MorphismProperty.Over.Hom.ext
  change Spec.map (CommRingCat.ofHom (((1 : Gal(B/A)) : B ≃ₐ[A] B) : B →+* B)) = 𝟙 _
  have : (((1 : Gal(B/A)) : B ≃ₐ[A] B) : B →+* B) = RingHom.id B := rfl
  rw [this, CommRingCat.ofHom_id, Spec.map_id]

/-- The constant index family `Fin 2 → ι` of the one-element Galois cover. -/
abbrev σ₂ : Fin 2 → (galoisFamily K A B).ι := fun _ ↦ PUnit.unit

omit [FiniteDimensional A B] [IsGalois A B] in
lemma sheet_proj (g : Fin 1 → Gal(B/A)) (k : Fin 2) :
    sheet K A B 1 (σ₂ K A B) g ≫ Cech.proj (galoisFamily K A B) (σ₂ K A B) k =
      autHom K A B (Fin.partialProd g k) :=
  WidePullback.lift_π _ _ _ _ k

end WeilConjectures.TraceFormula.Finiteness


