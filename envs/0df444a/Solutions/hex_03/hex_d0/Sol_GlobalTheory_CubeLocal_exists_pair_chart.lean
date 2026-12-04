-- Prove2me | solution 1 for GlobalTheory.CubeLocal.exists_pair_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:50:55.88542+00:00
-- url     : https://prove2.me/submissions/6d770af6-2ffe-4a1e-8ee8-f65bcca8a035

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_de.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_TrivPullCompIff
import Definitions.hex_90.hex_94.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsKerIffMinors
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_3f.hex_06.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NonemptyPerfectSectionsComplexOfSmoothProj
import Definitions.hex_2d.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsProjByOfIsPullback
import Definitions.hex_fe.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LineBundleTrivialBasicOpenOfTrivialFibreProductStatement
import Definitions.hex_59.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsProjByBaseChange
import Definitions.hex_f9.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_BijectiveAppTopBaseChange
import Definitions.hex_1f.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TheoremOfCubeLocallyTwoProjectiveFactors
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw GlobalTheory.AbLaw.CubeGen
noncomputable section
open GlobalTheory GlobalTheory.CubeLocal
variable {S : Scheme.{0}} (X Y Z : Over S)
namespace GlobalTheory.CubeLocal
theorem _root_.solution {T : Scheme.{0}} (t : T ⟶ S) :
    ∃ m : ((Over.pullback t).obj X ⊗ (Over.pullback t).obj Y).left ⟶ (X ⊗ Y).left,
      IsPullback m ((Over.pullback t).obj X ⊗ (Over.pullback t).obj Y).hom (X ⊗ Y).hom t := by
  set B := (Over.pullback t).obj X
  set C := (Over.pullback t).obj Y
  have hB : IsPullback (pullback.fst X.hom t) B.hom X.hom t := IsPullback.of_hasPullback _ _
  have hC : IsPullback (pullback.fst Y.hom t) C.hom Y.hom t := IsPullback.of_hasPullback _ _
  have h2 : IsPullback (fst X Y).left (snd X Y).left X.hom Y.hom := IsPullback.of_hasPullback _ _
  have hBC : IsPullback (fst B C).left (snd B C).left B.hom C.hom := IsPullback.of_hasPullback _ _
  have ho : IsPullback ((fst B C).left ≫ pullback.fst X.hom t) (snd B C).left X.hom
      (pullback.fst Y.hom t ≫ Y.hom) := by
    rw [hC.w]; exact hBC.paste_horiz hB
  obtain ⟨m, m₁, m₂⟩ : ∃ m : (B ⊗ C).left ⟶ (X ⊗ Y).left,
      m ≫ (fst X Y).left = (fst B C).left ≫ pullback.fst X.hom t ∧
      m ≫ (snd X Y).left = (snd B C).left ≫ pullback.fst Y.hom t :=
    ⟨h2.lift _ _ (by rw [ho.w, Category.assoc]), h2.lift_fst _ _ _, h2.lift_snd _ _ _⟩
  have hm : IsPullback m (snd B C).left (snd X Y).left (pullback.fst Y.hom t) :=
    IsPullback.of_right (by rw [m₁]; exact ho) m₂ h2
  refine ⟨m, ?_⟩
  rw [← Over.w (snd B C), ← Over.w (snd X Y)]
  exact hm.paste_vert hC
end GlobalTheory.CubeLocal
