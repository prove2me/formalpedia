-- Prove2me | solution 1 for WeilConjectures.P1Proper.Assembly.closedFibreVanishingDeg1_of_P1
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T18:56:00.890684+00:00
-- url     : https://prove2.me/submissions/2980ba38-2385-404d-a8bd-9c816e6441d5

import Mathlib
import Definitions.hex_24.hex_19.Def_WeilConjectures_Etale_CohColimEtaleHeavy1
import Definitions.hex_16.hex_fa.Def_WeilConjectures_Etale_TorsionColimitGlobalSectionsHeavy2
import Definitions.hex_34.hex_94.Def_WeilConjectures_P1Proper_AssemblyVanishHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.P1Proper.Assembly.closedFibreVanishingDeg1_of_P1`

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

attribute [local instance] WeilConjectures.P1Proper.Assembly.hasFiniteBiproducts_sheafV

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.P1Proper.Assembly

open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.P1Proper.Torsor0A5G

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {X Y : Scheme.{0}}
  (n : ℕ)

variable {A : Type} [CommRing A] [IsNoetherianRing A] [HenselianLocalRing A]

set_option maxHeartbeats 1600000 in

/-- Vanishing of $H^1$ on the closed fibre of $\mathbb P^1$ -/
theorem _root_.solution (hT : ∀ (M : Ab.{1}) [Finite M], TorsorClassHyp M)
    (hE : ESurj0A48 A) : P1BaseChange.ClosedFibreVanishingDeg1 A (IsLocalRing.maximalIdeal A) := by
  intro J hJ n hn
  refine subsingleton_of_forall_eq 0 fun ξ ↦ ?_
  let i := iκ A
  let L := smallEtalePullback i
  let F := LambdaInj.tors J n
  have hnF : n • 𝟙 F = 0 := LambdaInj.nsmul_id_tors J n
  have hF : HenselPair.IsTorsionSheaf F :=
    LambdaInj.isTorsionSheaf_of_nsmul_id (Nat.pos_of_ne_zero hn) hnF
  obtain ⟨K, _, _, D, c, ⟨hc⟩, ⟨e⟩, hD⟩ := TorsionColim.exists_isColimit_constructible F hF
  have : PreservesColimitsOfSize.{1, 1} L :=
    (smallEtalePullbackPushforwardAdjunction i).leftAdjoint_preservesColimits
  have hc' : IsColimit (L.mapCocone c) := isColimitOfPreserves L hc
  obtain ⟨k, x, hx⟩ := (CohColim.extCommutes_topL 1 hc').surj
    (ξ.comp (Ext.mk₀ (L.map e.inv)) (add_zero 1))
  have hx' : CohColim.push (L.map (c.ι.app k)) x = ξ.comp (Ext.mk₀ (L.map e.inv)) (add_zero 1) :=
    hx
  let ι : D.obj k ⟶ F := c.ι.app k ≫ e.hom
  have hξ : ξ = CohColim.push (L.map ι) x := by
    rw [Functor.map_comp, ← CohColim.push_push, hx', CohColim.push_apply,
      Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, ← Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Ext.comp_mk₀_id]

  let Dk := D.obj k
  let q := cokernel.π (n • 𝟙 Dk)
  have hι : (n • 𝟙 Dk) ≫ ι = 0 := by
    rw [Preadditive.nsmul_comp, Category.id_comp, ← Category.comp_id ι, ← Preadditive.comp_nsmul,
      hnF, comp_zero]
  let ι' : cokernel (n • 𝟙 Dk) ⟶ F := cokernel.desc _ ι hι
  have hqι : q ≫ ι' = ι := cokernel.π_desc _ _ _
  have hD' : IsConstructibleTorsion (cokernel (n • 𝟙 Dk)) :=
    isConstructibleTorsion_cokernel _ (hD k) (hD k)
  have hnD' : n • 𝟙 (cokernel (n • 𝟙 Dk)) = 0 := by
    rw [← cancel_epi q, comp_zero, Preadditive.comp_nsmul, Category.comp_id,
      ← Category.id_comp q, ← Preadditive.nsmul_comp, cokernel.condition]

  obtain ⟨G, a, ha, hG⟩ := exists_embedding_killsH1n n hT hE _ hD' hnD'
  obtain ⟨G', m, hm, hnG', hk⟩ := hG (CohColim.push (L.map (q ≫ a)) x)

  have : Mono (a ≫ m) := mono_comp _ _
  obtain ⟨ε, hε⟩ := exists_extend_tors J n (a ≫ m) hnG' ι'
  have hk' : CohColim.push (L.map m) (CohColim.push (L.map (q ≫ a)) x) = 0 := by
    rw [CohColim.push_apply]
    exact hk
  have hcomp : q ≫ (a ≫ m) ≫ ε = (q ≫ a) ≫ m ≫ ε := by simp only [Category.assoc]
  rw [hξ, ← hqι, ← hε, hcomp, L.map_comp (q ≫ a) (m ≫ ε), ← CohColim.push_push,
    L.map_comp m ε, ← CohColim.push_push, hk', map_zero]

end WeilConjectures.P1Proper.Assembly
end

end
