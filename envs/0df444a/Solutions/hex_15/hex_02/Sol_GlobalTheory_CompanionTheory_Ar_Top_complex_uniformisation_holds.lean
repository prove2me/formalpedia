-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.complex_uniformisation_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:32:17.44931+00:00
-- url     : https://prove2.me/submissions/53b66ba9-3c66-40a0-8ef3-1c972b9500c7

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_e9.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmModuliConsequenceOfAbelianSchemeLaws
import Definitions.hex_a5.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexUniformisationHolds
import Theorems.hex_e0.hex_0e.Thm_GlobalTheory_AbLaw_AllLaws_laws_of_h0_eq_one
import Theorems.hex_a8.hex_1c.Thm_GlobalTheory_AbLaw_finrank_sections_principal_polarisation_eq_one
import Theorems.hex_6c.hex_65.Thm_GlobalTheory_familyUnif_of_laws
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

theorem solution : N1c := by
  have component0 : _root_.ReciprocityTheory.ChartRestriction.G.Out.Laws ∧ _root_.ReciprocityTheory.ChartRestriction.G.Out.Laws2 :=
    _root_.GlobalTheory.AbLaw.AllLaws.laws_of_h0_eq_one _root_.GlobalTheory.AbLaw.finrank_sections_principal_polarisation_eq_one
  have repairedLemma := GlobalTheory.familyUnif_of_laws component0.1
  exact repairedLemma
