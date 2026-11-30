-- Prove2me | solution 1 for PositivityTheory.Xgn.SequenceRing.exists_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:44:56.524701+00:00
-- url     : https://prove2.me/submissions/65e493e9-650b-4717-bd37-9f0a91484577

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_2d.hex_55.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyCoordIdeal
import Definitions.hex_28.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalization
import Definitions.hex_92.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePoint
import Definitions.hex_3b.hex_98.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_MemOfIsIntegralLoc
import Theorems.hex_a6.hex_d1.Thm_PositivityTheory_Xgn_SequenceRing_adjoin_int_le
import Theorems.hex_0c.hex_a1.Thm_PositivityTheory_Xgn_SequenceRing_coe_incl
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.SequenceRing
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {κ : Type} {x : κ → Ω}
namespace PositivityTheory.Xgn.SequenceRing
theorem _root_.solution (O : Type) [CommRing O] [Algebra O Ω] (s : Set Ω) :
    ∃ emb : Algebra.adjoin ℤ s →+* Algebra.adjoin O s, ∀ b, (emb b : Ω) = b :=
  ⟨incl _ _ fun _ hb => adjoin_int_le O s hb, coe_incl _ _ _⟩
end PositivityTheory.Xgn.SequenceRing
