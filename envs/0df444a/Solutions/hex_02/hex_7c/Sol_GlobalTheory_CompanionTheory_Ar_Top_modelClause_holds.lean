-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.modelClause_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:35:32.075913+00:00
-- url     : https://prove2.me/submissions/84aefac1-a68b-4eca-b324-7c0e488541ed

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_f8.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModelClauseOfRankZero
import Definitions.hex_61.hex_70.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LevelAndHeckeOfZeroSignatureStatement
import Definitions.hex_33.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModelClauseHolds
import Theorems.hex_42.hex_07.Thm_GlobalTheory_CompanionTheory_Ar_Top_modelClause_of_rankZero
import Theorems.hex_f3.hex_c7.Thm_GlobalTheory_T_level_and_hecke_of_zero_signature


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
theorem _root_.solution :
    PartI ∧ N1ab ∧ N1c ∧
      ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H),
        ToroidalLevelCompatibility (D := D) ∧ ToroidalHeckeCompatibility (D := D) :=
  modelClause_of_rankZero GlobalTheory.T.level_and_hecke_of_zero_signature
end GlobalTheory.CompanionTheory.Ar.Top
