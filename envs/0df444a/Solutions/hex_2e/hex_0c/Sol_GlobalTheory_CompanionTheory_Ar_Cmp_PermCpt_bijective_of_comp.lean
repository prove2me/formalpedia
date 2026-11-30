-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cmp.PermCpt.bijective_of_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:46:32.404801+00:00
-- url     : https://prove2.me/submissions/66ecdb22-0c99-40a4-8dda-6fdc92dca431

import Mathlib
import Definitions.hex_04.hex_2e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpPair
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PadicIntegersHenselianFiniteResidue
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_e0.hex_55.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OpenImmersionCompStructureEqGeneric
import Definitions.hex_7b.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGeneric
import Definitions.hex_c5.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTiesDistinctGeneric
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial AlgebraicGeometry CategoryTheory NumberField Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (IsPullHerm imageZ blockFnField)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.PermCpt
open Limits
namespace GlobalTheory.CompanionTheory.Ar.Cmp.PermCpt
theorem _root_.solution {W X : Scheme.{0}} (j : W ⟶ X) [SurjectiveOnStalks j] {K : Type} [Field K] (x : Sp K ⟶ W)
    (h : Function.Bijective (Scheme.stalkClosedPointTo (x ≫ j)).hom) :
    Function.Bijective (Scheme.stalkClosedPointTo x).hom := by
  have e : Scheme.stalkClosedPointTo (x ≫ j) = j.stalkMap _ ≫ Scheme.stalkClosedPointTo x :=
    Scheme.stalkClosedPointTo_comp x j
  rw [e] at h
  refine ⟨fun a b hab => ?_, fun t => ?_⟩
  · obtain ⟨a', rfl⟩ := j.stalkMap_surjective _ a
    obtain ⟨b', rfl⟩ := j.stalkMap_surjective _ b
    exact congrArg _ (h.1 hab)
  · obtain ⟨a, rfl⟩ := h.2 t
    exact ⟨_, rfl⟩
end GlobalTheory.CompanionTheory.Ar.Cmp.PermCpt
