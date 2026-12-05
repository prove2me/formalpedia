-- Prove2me | Definitions.hex_24.hex_55.Def_WeilConjectures_PoincareDuality_AcycLocalReduce
-- name    : WeilConjectures_PoincareDuality_AcycLocalReduce
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:11:56.671964+00:00
-- url     : https://prove2.me/theorems/24558dfc-18b2-5251-a720-9bd0f448803d
-- title:
--   Reduction to a point of the affine line
-- statement:
--   For a geometric point $a$ of $\mathbb A^1_A$: `V₀ a` the identity affine neighbourhood, `bX`, `baseOSh` the maps from $A[X]$ and $A$ to $\mathcal O^{sh}_a$, `Px a` the prime of $a$ and `χx` the induced map $A[X]/P\to\Omega$; `tensorRight` the map $B\otimes_AK\to B\otimes_AK_1$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_5c.hex_17.Def_WeilConjectures_Etale_OShLiftOut
import Definitions.hex_65.hex_8f.Def_WeilConjectures_Etale_StrictHenselizationLimit
import Definitions.hex_95.hex_a6.Def_WeilConjectures_PoincareDuality_AcycLocalA1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Reduction to a point of the affine line -/

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Polynomial IsLocalRing
open scoped TensorProduct

namespace WeilConjectures.PoincareDuality.AcycLocal

open WeilConjectures.Etale WeilConjectures.Etale.Henselization

section Base

variable {A : Type} [CommRing A] {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (a : Spec (.of Ω) ⟶ Spec (.of A[X]))

/-- The identity affine étale neighbourhood of `a`. -/
def V₀ : ANbhd a :=
  ⟨⟨Scheme.Etale.mk (𝟙 _), Over.homMk a (Category.comp_id a)⟩,
    (inferInstance : IsAffine (Spec (.of A[X])))⟩

/-- The map from `A[X]` to the strict henselization at `a`. -/
def bX : A[X] →+* OSh a :=
  (colimit.ι (shDiagram a) (op (V₀ a).1)).hom.comp (stageAlg a (V₀ a).1)

/-- The map from `A` to the strict henselization at `a`. -/
def baseOSh : A →+* OSh a := (bX a).comp C

/-- The morphism from an étale neighbourhood to the identity neighbourhood. -/
def toV₀ (V : Nbhd a) : V ⟶ (V₀ a).1 :=
  ⟨MorphismProperty.Over.homMk V.1.hom (Category.comp_id _), by
    apply Over.OverMorphism.ext
    first
      | exact Over.w V.2
      | (change V.2.left ≫ V.1.hom = a; exact Over.w V.2)
      | simpa using Over.w V.2⟩

lemma ker_ptR :
    RingHom.ker (ptR a) = ((a default : Spec (.of A[X])) : PrimeSpectrum A[X]).asIdeal := by
  conv_rhs => rw [← Spec.map_preimage a]
  ext r
  rw [RingHom.mem_ker]
  change _ ↔ (Spec.preimage a).hom r ∈ PrimeSpectrum.asIdeal (default : Spec (.of Ω))
  rw [Ideal.eq_bot_of_prime (PrimeSpectrum.asIdeal (default : Spec (.of Ω))), Ideal.mem_bot]
  rfl

end Base

section TensorRight

variable {A : Type} [CommRing A] (B : Type) [CommRing B] [Algebra A B] {K : Type} [Field K]
  (φ : A →+* K) (K₁ : Type) [Field K₁] [Algebra K K₁]

/-- The map `B ⊗[A] K ⟶ B ⊗[A] K₁` induced by `K ⟶ K₁`. -/
def tensorRight :
    letI := φ.toAlgebra; letI := ((algebraMap K K₁).comp φ).toAlgebra
    B ⊗[A] K →+* B ⊗[A] K₁ :=
  letI := φ.toAlgebra; letI := ((algebraMap K K₁).comp φ).toAlgebra
  (Algebra.TensorProduct.map (AlgHom.id A B)
    ({ algebraMap K K₁ with commutes' := fun _ ↦ rfl } : K →ₐ[A] K₁)).toRingHom

end TensorRight

section Main

variable {A : Type} [CommRing A] [HenselianLocalRing A] [IsSepClosed (ResidueField A)]
  [IsNoetherianRing A] {Ω : Type} [Field Ω] [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ Spec (.of A[X]))

/-- The prime of `A[X]` at the point `a`. -/
abbrev Px : Ideal A[X] := ((a default : Spec (.of A[X])) : PrimeSpectrum A[X]).asIdeal

variable [hPm : (Px a).IsMaximal] (hPc : (Px a).comap C = maximalIdeal A)

/-- The map `A[X] ⧸ P ⟶ Ω` induced by `a`. -/
def χx : A[X] ⧸ Px a →+* Ω :=
  Ideal.Quotient.lift (Px a) (ptR a) fun r hr ↦ by
    rw [← RingHom.mem_ker, ker_ptR]; exact hr

end Main

end WeilConjectures.PoincareDuality.AcycLocal


