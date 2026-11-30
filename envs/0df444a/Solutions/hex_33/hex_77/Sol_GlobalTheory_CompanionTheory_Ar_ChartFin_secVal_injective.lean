-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ChartFin.secVal_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:55:28.346387+00:00
-- url     : https://prove2.me/submissions/bf3808f0-156b-4087-a7a4-eaf268d5886e

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_85.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatingModelChartCompat
import Theorems.hex_fc.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_ChartFin_genMap_germ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ChartFin
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField TopologicalSpace
variable {X X' : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω']
namespace GlobalTheory.CompanionTheory.Ar.ChartFin
theorem _root_.solution {ξ : Spec (CommRingCat.of Ω) ⟶ X} (hall : ∀ q : X, genPt ξ ⤳ q)
    (hinj : ∀ p : Cpt ξ, Function.Injective (genMap ξ p)) (U : X.Opens) (h : genPt ξ ∈ U) :
    Function.Injective (secVal ξ U h) := by
  intro s t e
  refine TopCat.Presheaf.section_ext X.sheaf U s t fun q hq => ?_
  apply hinj ⟨q, hall q⟩
  change genMap ξ ⟨q, hall q⟩ (X.presheaf.germ U q hq s) = genMap ξ ⟨q, hall q⟩ (X.presheaf.germ U q hq t)
  rw [genMap_germ ξ h hq, genMap_germ ξ h hq, e]
end GlobalTheory.CompanionTheory.Ar.ChartFin
