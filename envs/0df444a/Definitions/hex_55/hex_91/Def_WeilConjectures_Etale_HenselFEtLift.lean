-- Prove2me | Definitions.hex_55.hex_91.Def_WeilConjectures_Etale_HenselFEtLift
-- name    : WeilConjectures_Etale_HenselFEtLift
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T07:16:36.193087+00:00
-- url     : https://prove2.me/theorems/55914f2f-07f9-53f0-a0fb-f7e98d21e9e9
-- title:
--   Kernels of comparison maps for lifts of étale algebras
-- statement:
--   Let $A$ be a commutative ring and $I$ an ideal. Two statements identify the kernel of a comparison map with the extended ideal.
--
--   - If $C$ is an $A$-algebra, $B$ an $A/I$-algebra and $(A/I)\otimes_AC\cong B$ as $A/I$-algebras, then the kernel of the induced map $C\to B$ is $IC$.
--   - If $C_0\to C$ is the localization at an element $j$, and $g_0\colon C_0\to B$ is an $A$-algebra map with kernel $IC_0$ sending $j$ to a unit, then the induced map $C\to B$ has kernel $IC$.
--
--   These are the two technical steps used to lift an étale $A/I$-algebra to an étale $A$-algebra; the lifting theorem itself is not in this bundle.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 143.10 (tag 04D1), p. 385, of whose proof these are steps. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Kernels of comparison maps for lifts of étale algebras -/

noncomputable section

open scoped TensorProduct

namespace WeilConjectures.Etale.HenselPair

universe u

variable {A : Type u} [CommRing A]

theorem ker_tensorQuotientComparison'
    (I : Ideal A) {C B : Type u} [CommRing C] [CommRing B] [Algebra A C]
    [Algebra (A ⧸ I) B] [Algebra A B] [IsScalarTower A (A ⧸ I) B]
    (E : (A ⧸ I) ⊗[A] C ≃ₐ[A ⧸ I] B) :
    RingHom.ker
        (((E.toAlgHom.restrictScalars A).comp
          Algebra.TensorProduct.includeRight).toRingHom) =
      I.map (algebraMap A C) := by
  ext x
  rw [RingHom.mem_ker]
  change E (1 ⊗ₜ[A] x) = 0 ↔ _
  rw [← map_zero E, E.injective.eq_iff,
    ← Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk,
    ← map_zero (Algebra.TensorProduct.quotIdealMapEquivQuotTensor C I),
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor C I).injective.eq_iff,
    Ideal.Quotient.eq_zero_iff_mem]

set_option maxHeartbeats 800000 in
theorem ker_localizationLift'
    (I : Ideal A) {C₀ C B : Type u} [CommRing C₀] [CommRing C] [CommRing B]
    [Algebra A C₀] [Algebra C₀ C] [Algebra A C] [Algebra A B]
    [IsScalarTower A C₀ C]
    (j : C₀) [IsLocalization (Submonoid.powers j) C]
    (g₀ : C₀ →ₐ[A] B) (hj : IsUnit (g₀ j))
    (hker₀ : RingHom.ker g₀.toRingHom = I.map (algebraMap A C₀)) :
    let g : C →ₐ[A] B :=
      IsLocalization.liftAlgHom (M := Submonoid.powers j)
        (f := g₀) (fun y ↦
          (show Submonoid.powers j ≤ (IsUnit.submonoid B).comap g₀ from
            Submonoid.powers_le.mpr hj) y.property)
    RingHom.ker g.toRingHom = I.map (algebraMap A C) := by
  let g : C →ₐ[A] B :=
    IsLocalization.liftAlgHom (M := Submonoid.powers j)
      (f := g₀) (fun y ↦
        (show Submonoid.powers j ≤ (IsUnit.submonoid B).comap g₀ from
          Submonoid.powers_le.mpr hj) y.property)
  have hmap : I.map (algebraMap A C) =
      (I.map (algebraMap A C₀)).map (algebraMap C₀ C) := by
    rw [Ideal.map_map, IsScalarTower.algebraMap_eq A C₀ C]
  have hgmap (x : C₀) : g (algebraMap C₀ C x) = g₀ x := by
    exact IsLocalization.lift_eq _ _
  ext z
  constructor
  · intro hz
    rw [RingHom.mem_ker] at hz
    change g z = 0 at hz
    obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj (Submonoid.powers j) z
    rw [hmap, IsLocalization.mem_map_algebraMap_iff (Submonoid.powers j)]
    refine ⟨⟨⟨r, ?_⟩, s⟩, hrs⟩
    rw [← hker₀, RingHom.mem_ker]
    change g₀ r = 0
    have := congrArg g hrs
    rw [map_mul, hz, zero_mul, hgmap] at this
    simpa only [Prod.fst, Prod.snd] using this.symm
  · intro hz
    rw [hmap, IsLocalization.mem_map_algebraMap_iff (Submonoid.powers j)] at hz
    obtain ⟨⟨⟨r, hr⟩, s⟩, hrs⟩ := hz
    rw [RingHom.mem_ker]
    change g z = 0
    have hrs' := congrArg g hrs
    rw [map_mul, hgmap, hgmap] at hrs'
    have hgr : g₀ r = 0 := by
      have : r ∈ RingHom.ker g₀.toRingHom := by
        rw [hker₀]
        exact hr
      exact this
    rw [hgr] at hrs'
    have hsunit : IsUnit (g₀ (s : C₀)) :=
      (show Submonoid.powers j ≤ (IsUnit.submonoid B).comap g₀ from
        Submonoid.powers_le.mpr hj) s.property
    exact (IsUnit.mul_left_eq_zero hsunit).mp hrs'

end WeilConjectures.Etale.HenselPair


