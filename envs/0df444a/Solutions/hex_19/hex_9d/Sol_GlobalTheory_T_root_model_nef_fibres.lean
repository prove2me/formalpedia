-- Prove2me | solution 1 for GlobalTheory.T.root_model_nef_fibres
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:31:11.423541+00:00
-- url     : https://prove2.me/submissions/531710dd-14db-4c89-b5f3-16c3a378ed32

import Mathlib
import Definitions.hex_4b.hex_93.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RootModelNefFibres
import Definitions.hex_98.hex_01.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExists
import Definitions.hex_11.hex_0d.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeLatticeFlagStatement
import Definitions.hex_6a.hex_91.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_TrivFlagHodgeStatement
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PadicIntegersHenselianFiniteResidue
import Definitions.hex_cd.hex_b2.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeComparisonCompatibility
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_30.hex_8a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NumberField
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_d1.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RootModelNefFibresStatement
import Theorems.hex_c6.hex_5d.Thm_GlobalTheory_CompanionTheory_Ar_Top_rootModel_nefFib_zero_one_of_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.LowerBoundFree (ComponentData ComponentSetting degMu ArLimExists slX)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Ψ : Type) [Fintype Ψ] (N : ℕ) (M : RootModel Ψ N), (∀ k, 0 ≤ M.A.a k) → M.NefFib 0 1 := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Top.rootModel_nefFib_zero_one_of_nonneg | exact GlobalTheory.CompanionTheory.Ar.Top.rootModel_nefFib_zero_one_of_nonneg | (intros; apply GlobalTheory.CompanionTheory.Ar.Top.rootModel_nefFib_zero_one_of_nonneg <;> assumption)
end _root_.GlobalTheory.T
