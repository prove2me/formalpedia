-- Prove2me | solution 1 for GlobalTheory.LN.Model.bijective_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:01:37.989851+00:00
-- url     : https://prove2.me/submissions/a65b43fb-7d36-4fc5-923c-07dcd7d30b5b

import Mathlib
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_cc.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoAppTopOfIsPullbackOfSurjective
import Definitions.hex_a7.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsStandardSmoothOfRelativeDimensionAwayJacobian
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_f6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecExtendOfNonzeroLocus
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_05.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArcBaseExamples
import Theorems.hex_f9.hex_34.Thm_GlobalTheory_ProperFunctions_isIso_appTop_of_isAffine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.LN GlobalTheory.LN.Model
variable {Z : Scheme.{0}} (G : Over Z) (A : LB Z) (N : ℕ)
namespace GlobalTheory.LN.Model
theorem _root_.solution [IsProper G.hom] [Flat G.hom] [GeometricallyIntegral G.hom] {V : Type} [CommRing V] [IsNoetherianRing V]
    (χ : Sp V ⟶ Z) : Function.Bijective (fst (Over.mk χ) G).left.appTop.hom := by
  have H : IsPullback (snd (Over.mk χ) G).left (fst (Over.mk χ) G).left G.hom χ := (IsPullback.of_hasPullback χ G.hom).flip
  have : IsProper (fst (Over.mk χ) G).left := MorphismProperty.of_isPullback H ‹_›
  have : Flat (fst (Over.mk χ) G).left := MorphismProperty.of_isPullback H ‹_›
  have : GeometricallyIntegral (fst (Over.mk χ) G).left := MorphismProperty.of_isPullback H ‹_›
  have : IsAffine (Over.mk χ).left := inferInstanceAs (IsAffine (Sp V))
  have : IsLocallyNoetherian (Over.mk χ).left := inferInstanceAs (IsLocallyNoetherian (Sp V))
  have := ProperFunctions.isIso_appTop_of_isAffine (fst (Over.mk χ) G).left
  exact ConcreteCategory.bijective_of_isIso _
end GlobalTheory.LN.Model
