-- Prove2me | solution 1 for WeilConjectures.HigherDirectImage.Curve.rqLcc_const_zmod_of_prime
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T19:04:46.910862+00:00
-- url     : https://prove2.me/submissions/c05ba219-958a-443a-9ad8-8eabc86d429e

import Mathlib
import Definitions.hex_fc.hex_25.Def_WeilConjectures_HigherDirectImage_CurveLccDevissage

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.HigherDirectImage.Curve.rqLcc_const_zmod_of_prime`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private FiniteFields.Etale.middleLiftCover FiniteFields.Etale.relationCover FiniteFields.Etale.relationPointCover FiniteFields.Etale.relationPointIndex FiniteFields.Etale.relationPointMiddleCoefficient FiniteFields.Etale.relationPointMiddleSubgroup FiniteFields.Etale.relationPointParameter FiniteFields.Etale.relationPointScheme FiniteFields.Etale.relationPulledSequence from Definitions.hex_e4.hex_eb.Def_FiniteFields_Etale_FiniteConstantExtension

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace FiniteFields.Etale
open private middleLiftCover relationCover relationPointCover relationPointIndex relationPointMiddleCoefficient relationPointMiddleSubgroup relationPointParameter relationPointScheme relationPulledSequence from Definitions.hex_e4.hex_eb.Def_FiniteFields_Etale_FiniteConstantExtension

set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry

universe u

section LocalConstantExtension

variable {X : Scheme.{u}} (S : ShortComplex (SmallEtaleAbelianSheaf X))
  (hS : S.ShortExact) (A C : Ab.{u + 1})
  (eA : S.X₁ ≅ (constantSheaf (smallEtaleSiteTopology X) Ab.{u + 1}).obj A)
  (eC : S.X₃ ≅ (constantSheaf (smallEtaleSiteTopology X) Ab.{u + 1}).obj C)
  [Finite (ToType A)] [Finite (ToType C)]

include hS

include A eA

private instance relationPointMiddleCoefficient_finite
    (j : (middleLiftCover S hS C eC).I₀)
    (y : (relationPointCover S hS A C eA eC j).I₀) :
    Finite (ToType (relationPointMiddleCoefficient S hS A C eA eC j y)) := by
  let f : ToType A × ToType C →
      ToType (relationPointMiddleCoefficient S hS A C eA eC j y) :=
    fun ac => ⟨relationPointParameter S hS A C eA eC j y ac, ⟨ac, rfl⟩⟩
  apply Finite.of_surjective f
  rintro ⟨z, ⟨ac, rfl⟩⟩
  exact ⟨ac, rfl⟩

end LocalConstantExtension

section GlobalConstantExtension

variable {X : Scheme.{u}}
  (S : ShortComplex (SmallEtaleAbelianSheaf X))
  (hS : S.ShortExact)

include hS

end GlobalConstantExtension

end FiniteFields.Etale
end

end

section

open private FiniteFields.Etale.smallEtaleMap FiniteFields.Etale.smallEtaleMap_compatiblePreserving FiniteFields.Etale.smallEtaleMap_coverPreserving from Definitions.hex_42.hex_9d.Def_FiniteFields_Etale_FiniteConstantMorphism

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace FiniteFields.Etale
open private smallEtaleMap smallEtaleMap_compatiblePreserving smallEtaleMap_coverPreserving from Definitions.hex_42.hex_9d.Def_FiniteFields_Etale_FiniteConstantMorphism

set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry
open CategoryTheory.MorphismProperty

universe u

private instance smallEtaleMap_isContinuous {X : Scheme.{u}} (U : SmallEtaleSite X) :
    (smallEtaleMap U).IsContinuous
      (smallEtaleSiteTopology U.left) (smallEtaleSiteTopology X) :=
  Functor.isContinuous_of_coverPreserving
    (smallEtaleMap_compatiblePreserving U) (smallEtaleMap_coverPreserving U)

end FiniteFields.Etale
end

end

section

open private FiniteFields.Etale.finiteLocallyConstantMorphismCoefficient FiniteFields.Etale.finiteLocallyConstantMorphismCover from Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped ZeroObject

namespace FiniteFields.Etale
open private finiteLocallyConstantMorphismCoefficient finiteLocallyConstantMorphismCover from Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems

set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry

universe u

private instance finiteLocallyConstantKernelCoefficient_finite
    {X : Scheme.{u}} {F G : SmallEtaleAbelianSheaf X} (φ : F ⟶ G)
    (P : FiniteLocallyConstantPresentation F)
    (Q : FiniteLocallyConstantPresentation G)
    (j : (finiteLocallyConstantMorphismCover φ P Q).I₀) :
    Finite (ToType (kernel (finiteLocallyConstantMorphismCoefficient φ P Q j))) := by
  letI := P.coefficient_finite j.1.1
  apply Finite.of_injective
    (kernel.ι (finiteLocallyConstantMorphismCoefficient φ P Q j))
  rw [← AddCommGrpCat.mono_iff_injective]
  infer_instance

private instance finiteLocallyConstantCokernelCoefficient_finite
    {X : Scheme.{u}} {F G : SmallEtaleAbelianSheaf X} (φ : F ⟶ G)
    (P : FiniteLocallyConstantPresentation F)
    (Q : FiniteLocallyConstantPresentation G)
    (j : (finiteLocallyConstantMorphismCover φ P Q).I₀) :
    Finite (ToType (cokernel (finiteLocallyConstantMorphismCoefficient φ P Q j))) := by
  letI := Q.coefficient_finite j.1.2
  apply Finite.of_surjective
    (cokernel.π (finiteLocallyConstantMorphismCoefficient φ P Q j))
  rw [← AddCommGrpCat.epi_iff_surjective]
  infer_instance

end FiniteFields.Etale
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
open scoped ZeroObject

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale WeilConjectures.P1Proper.JShriek WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false

section Extension

variable {Xb V : Scheme.{0}} (f : Xb ⟶ V) {S : ShortComplex (SmallEtaleAbelianSheaf Xb)}
  (hS : S.ShortExact)

end Extension

section Prime

variable {Xb V : Scheme.{0}} (f : Xb ⟶ V)

/-- Dévissage to prime coefficients -/
theorem _root_.solution (n : ℕ) [NeZero n]
    (h : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → RqLcc f (const Xb (zmodAb.{0} ℓ))) :
    RqLcc f (const Xb (zmodAb.{0} n)) := by
  have key : ∀ n : ℕ, n ≠ 0 → (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → RqLcc f (const Xb (zmodAb.{0} ℓ))) →
      RqLcc f (const Xb (zmodAb.{0} n)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn h
      by_cases h1 : n = 1
      · subst h1
        exact rqLcc_const_one f
      obtain ⟨ℓ, hℓ, hdvd⟩ := Nat.exists_prime_and_dvd h1
      obtain ⟨m, rfl⟩ := hdvd
      have hm : m ≠ 0 := by
        rintro rfl
        exact hn (mul_zero ℓ)
      have : NeZero m := ⟨hm⟩
      have : NeZero ℓ := ⟨hℓ.ne_zero⟩
      have hlt : m < ℓ * m := by
        have := hℓ.two_le
        nlinarith [Nat.pos_of_ne_zero hm]
      exact rqLcc_const_mul f ℓ m (h ℓ hℓ (dvd_mul_right ℓ m))
        (ih m hlt hm (fun p hp hpm ↦ h p hp (Dvd.dvd.mul_left hpm ℓ)))
  exact key n (NeZero.ne n) h

end Prime

end WeilConjectures.HigherDirectImage.Curve
end

end
