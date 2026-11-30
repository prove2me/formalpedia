-- Prove2me | solution 1 for GlobalTheory.AbelianLocusCover.mono_of_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:25:39.872362+00:00
-- url     : https://prove2.me/submissions/d79806dc-4391-4b20-9560-1c3fc1b2eed5

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_17.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLatticeTorsionHom
import Definitions.hex_13.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFiniteEtaleSurjective
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_66.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoStalkMapOfFlatOfSurjectiveOnStalks
import Definitions.hex_fd.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericPartDenseProOpen
import Definitions.hex_a5.hex_22.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MapToUniversalObjectUnique
import Definitions.hex_30.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelDescentCoefficientField
import Definitions.hex_60.hex_22.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EtaleAndSurjectiveOfDensePartMonoFiniteEtale
import Definitions.hex_ee.hex_09.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AbelianLocusFiniteEtale

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
open GlobalTheory GlobalTheory.AbelianLocusCover
namespace GlobalTheory.AbelianLocusCover
theorem _root_.solution {X S₀ S Z : Scheme.{0}} (i : X ⟶ Z) (p : Z ⟶ S) (e : X ⟶ S₀) (j : S₀ ⟶ S) [Mono j] [Etale e]
    (w : i ≫ p = e ≫ j) (h : ∀ (k : Type) [Field k] (y y' : Sp k ⟶ X), y ≫ i = y' ≫ i → y = y') : Mono i := by
  let i₀ : X ⟶ pullback p j := pullback.lift i e w
  have h₁ : i₀ ≫ pullback.fst p j = i := pullback.lift_fst _ _ _
  have h₂ : i₀ ≫ pullback.snd p j = e := pullback.lift_snd _ _ _
  have : FormallyUnramified (i₀ ≫ pullback.snd p j) := by rw [h₂]; infer_instance
  have : LocallyOfFiniteType (i₀ ≫ pullback.snd p j) := by rw [h₂]; infer_instance
  have : FormallyUnramified i₀ := FormallyUnramified.of_comp i₀ (pullback.snd p j)
  have : LocallyOfFiniteType i₀ := locallyOfFiniteType_of_comp i₀ (pullback.snd p j)
  have hs : Surjective (pullback.diagonal i₀) :=
    ((tfae_universallyInjective i₀).out 1 3).1 fun (k : Type) [Field k] y y' (e' : y ≫ i₀ = y' ≫ i₀) =>
      h k y y' (by rw [← h₁, ← Category.assoc, e', Category.assoc])
  have : IsIso (pullback.diagonal i₀) := (isIso_iff_isOpenImmersion_and_surjective _).2 ⟨inferInstance, hs⟩
  have : Mono i₀ := (pullback.isIso_diagonal_iff i₀).1 this
  rw [← h₁]
  infer_instance
end GlobalTheory.AbelianLocusCover
