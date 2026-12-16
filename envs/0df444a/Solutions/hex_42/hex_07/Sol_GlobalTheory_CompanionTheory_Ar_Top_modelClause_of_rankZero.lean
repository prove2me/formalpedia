-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.modelClause_of_rankZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:46:39.261184+00:00
-- url     : https://prove2.me/submissions/cd5d13c6-4dae-4e2c-adec-52d1c1a9603b

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_89.hex_94.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PartIHolds
import Definitions.hex_1a.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModuliSchemesExist
import Definitions.hex_a5.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexUniformisationHolds
import Definitions.hex_4e.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LevelMapsHeckePointsOfPos
import Definitions.hex_f8.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModelClauseOfRankZero
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_15.hex_02.Thm_GlobalTheory_CompanionTheory_Ar_Top_complex_uniformisation_holds
import Theorems.hex_57.hex_00.Thm_GlobalTheory_CompanionTheory_Ar_Top_levelMaps_heckePoints_of_pos
import Theorems.hex_61.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_Top_moduli_schemes_exist
import Theorems.hex_69.hex_3f.Thm_GlobalTheory_CompanionTheory_Ar_Top_partI_holds
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
namespace GlobalTheory.CompanionTheory.Ar.Top
theorem _root_.solution
    (hz : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H),
      D.p + D.q = 0 → ToroidalLevelCompatibility (H := H) (D := D) ∧ ToroidalHeckeCompatibility (H := H) (D := D)) :
    PartI ∧ N1ab ∧ N1c ∧
      ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H),
        ToroidalLevelCompatibility (D := D) ∧ ToroidalHeckeCompatibility (D := D) := by
  refine ⟨partI_holds, moduli_schemes_exist, complex_uniformisation_holds, ?_⟩
  intro E _ _ _ H D
  by_cases h : D.p + D.q = 0
  · exact hz E H D h
  · exact levelMaps_heckePoints_of_pos E H D (by omega)
end GlobalTheory.CompanionTheory.Ar.Top
