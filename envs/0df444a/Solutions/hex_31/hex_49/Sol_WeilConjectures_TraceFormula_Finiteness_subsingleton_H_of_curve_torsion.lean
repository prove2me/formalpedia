-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.subsingleton_H_of_curve_torsion
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:35:20.503423+00:00
-- url     : https://prove2.me/submissions/afbedb31-8067-4bd7-87cf-8eb49795cf6b

import Mathlib
import Definitions.hex_82.hex_9c.Def_WeilConjectures_TraceFormula_FinitenessCdCurveTorsion
import Theorems.hex_33.hex_72.Thm_WeilConjectures_TraceFormula_Finiteness_subsingleton_H_of_curve

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.subsingleton_H_of_curve_torsion`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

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

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale Abelian

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {X : Scheme.{0}} (c : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X]
  [SmoothOfRelativeDimension 1 c]

set_option maxHeartbeats 1600000 in
include c in

/-- Cohomological dimension of a curve for torsion sheaves prime to the characteristic -/
theorem _root_.solution [IsAlgClosed k] [CompactSpace X] [QuasiSeparatedSpace X]
    [Algebra (RatFunc k) X.functionField] [FiniteDimensional (RatFunc k) X.functionField]
    (n : ℕ) (hn : (n : k) ≠ 0) :
    ∀ F : SmallEtaleAbelianSheaf X,
      IsFiniteLocallyConstant ((smallEtalePullback (genericMap X)).obj F) →
        n • 𝟙 F = 0 → ∀ q, Subsingleton (F.H (q + 3)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro F hF hnF q
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · interval_cases n
    · exact absurd Nat.cast_zero hn
    · rw [one_smul] at hnF
      exact subsingleton_H_of_isZero ((IsZero.iff_id_eq_zero F).mpr hnF) _
  let ℓ := n.minFac
  have hℓp : ℓ.Prime := Nat.minFac_prime (by omega)
  have : Fact ℓ.Prime := ⟨hℓp⟩
  obtain ⟨m, hm⟩ := Nat.minFac_dvd n
  have hm' : m < n := by
    rw [hm]
    exact lt_mul_left (Nat.pos_of_ne_zero fun h ↦ by simp [h] at hm; omega) hℓp.one_lt
  have hcast : (n : k) = (ℓ : k) * (m : k) := by rw [hm, Nat.cast_mul]
  have hℓk : (ℓ : k) ≠ 0 := fun h ↦ hn (by rw [hcast, h, zero_mul])
  have hmk : (m : k) ≠ 0 := fun h ↦ hn (by rw [hcast, h, mul_zero])

  have : NeZero (ℓ : k) := ⟨hℓk⟩
  obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k ℓ
  let φ : k →+* X.functionField :=
    (algebraMap (RatFunc k) X.functionField).comp (algebraMap k (RatFunc k))
  have hζ := hζ₀.map_of_injective φ.injective

  let f : F ⟶ F := ℓ • 𝟙 F
  let Ssub := ShortComplex.mk (kernel.ι f) f (kernel.condition f)
  have hSsub : Ssub.Exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel f)
  let d := cokernel.desc Ssub.f Ssub.g Ssub.zero
  have hd : Mono d := hSsub.mono_cokernelDesc
  have hS := shortExact_cokernel (kernel.ι f)
  have hℓA : ℓ • 𝟙 (kernel f) = 0 := by
    rw [← cancel_mono (kernel.ι f), Preadditive.nsmul_comp, Category.id_comp, zero_comp]
    have h := kernel.condition f
    change kernel.ι f ≫ (ℓ • 𝟙 F) = 0 at h
    rwa [Preadditive.comp_nsmul, Category.comp_id] at h
  have hmB : m • 𝟙 (cokernel (kernel.ι f)) = 0 := by
    rw [← cancel_mono d, ← cancel_epi (cokernel.π (kernel.ι f)), zero_comp, comp_zero,
      Preadditive.nsmul_comp, Category.id_comp, Preadditive.comp_nsmul, cokernel.π_desc]
    change m • (ℓ • 𝟙 F) = 0
    rw [smul_smul, mul_comm, ← hm, hnF]
  have hA : IsFiniteLocallyConstant ((smallEtalePullback (genericMap X)).obj (kernel f)) :=
    lcc_pullback_kernel _ f hF hF
  have hB : IsFiniteLocallyConstant
      ((smallEtalePullback (genericMap X)).obj (cokernel (kernel.ι f))) :=
    lcc_pullback_cokernel _ (kernel.ι f) hA hF
  have h1 : Subsingleton ((kernel f).H (q + 3)) :=
    subsingleton_H_of_curve c ℓ hζ (kernel f) hA hℓA q
  have h3 : Subsingleton ((cokernel (kernel.ι f)).H (q + 3)) :=
    ih m hm' hmk _ hB hmB q
  exact @subsingleton_H_middle _ _ hS (q + 3) h1 h3

end WeilConjectures.TraceFormula.Finiteness
end

end
