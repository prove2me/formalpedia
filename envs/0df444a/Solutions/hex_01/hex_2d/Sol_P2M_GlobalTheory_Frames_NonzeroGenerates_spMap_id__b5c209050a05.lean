-- Prove2me | solution 1 for P2M_GlobalTheory_Frames_NonzeroGenerates_spMap_id__b5c209050a05
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:11:14.374129+00:00
-- url     : https://prove2.me/submissions/79b0a51a-7d36-4f1d-ab15-75f68f04533e

import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_UnivFrame
import Definitions.hex_6d.hex_51.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLocalGeneratorStableBaseChangeStatement
import Definitions.hex_15.hex_62.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueGlueSectionsPrincipalCoverStatement
import Definitions.hex_a1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueScaledBaseChangeFibreSectionStatement
import Definitions.hex_b4.hex_63.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FibreSectionGeneratesOfNowhereZero
import Definitions.hex_1b.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ScaledBaseChangeFibreSectionCalculusStatement
import Definitions.hex_15.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ScaledBaseChangeFibreSectionNonvanishingIffStatement
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Mathlib
import Mathlib.Tactic
import Theorems.hex_a6.hex_2e.Thm_P2M_GlobalTheory_Frames_SecCalc_spMap_id__02584de24f07
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames
noncomputable section
open GlobalTheory GlobalTheory.Frames GlobalTheory.Frames.NonzeroGenerates
theorem _root_.solution {A : Type} [CommRing A] : spMap (RingHom.id A) = 𝟙 (Sp A)  := by
  first
    | (apply CategoryTheory.Over.OverMorphism.ext; simp [spMap])
    | (ext; simp [spMap])
    | simp [spMap]
    | (unfold spMap; rfl)
    | (unfold spMap; apply Over.OverMorphism.ext; simp)



