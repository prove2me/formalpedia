-- Prove2me | solution 1 for GlobalTheory.VarietyModelRecord.record_tied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:01:44.625159+00:00
-- url     : https://prove2.me/submissions/a37f24b2-30b7-44e6-9054-2fa458acfa1c

import Mathlib
import Definitions.hex_13.hex_1c.Def_Formalism_LocalToGlobal_LatticeGeometry_ViewsC
import Definitions.hex_99.hex_c7.Def_Formalism_SharpRestriction_Divisibility_PrinLevClass
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_cc.hex_31.Def_Formalism_SharpRestriction_Divisibility_KudlaSiegelWeil
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_a3.hex_ba.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_SubsingletonRankIndicatorIff
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightAlgebra
import Definitions.hex_6a.hex_9c.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_LiftErrorLocal
import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_96.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsProvisionalShimX
import Definitions.hex_60.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubRkOfPsiOfEqRkOfCEmb
import Definitions.hex_3f.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsProvisionalDivX
import Definitions.hex_fa.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VarietyWithModels
import Theorems.hex_dd.hex_a1.Thm_GlobalTheory_VarietyModelRecord_models_of_eq
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_90.hex_0c.Thm_Formalism_L2_Geo_datW_N


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Geo NumberField IsDedekindDomain
open Formalism.L2.Geo.PadPkg (md)
open GlobalTheory GlobalTheory.VarietyModelRecord
variable {D : D7} {G : DV.Geo D.what₂.LL} {Lev : Type}
namespace GlobalTheory.VarietyModelRecord
theorem _root_.solution (X₀ : DivX D) (F : ShimFam D G Lev)
    (iM : ∀ j (c : (F.Uw j).Comp), (X₀.MjH j).V →ₗ[D.what₂.LL] G.Fn ((F.Uw j).alg.Yv c))
    (hiM : ∀ j c x, iM j c x ∈ G.H0 ((F.Uw j).alg.Yv c) ((F.Uw j).alg.Lw c
      (fun τ i => DV.kapW D j τ (Fin.cast (datW_N D F.κg j) i))))
    (dH : ∀ j, (F.Uw j).Comp → D.what₂.Tau → ℝ) :
    TiedX (jC := F.jC) (ng := F.ng) (record X₀ F iM hiM dH) F.levPr F.levPr_prime F.κg
      (fun _ _ => Equiv.refl _) F.U (fun _ _ _ => Equiv.refl _) where
  shv :=
    { lev := rfl
      shv := fun w h => congrArg VarietyWithModels.shv (atSpace_datum F w h) }
  pl :=
    { wt := fun _ _ _ => rfl
      jc := fun _ _ _ => rfl
      mp := fun w h p _ => (models_of_eq F w h _ (atSpace_datum F w h) p).1
      md := fun w h p _ => (models_of_eq F w h _ (atSpace_datum F w h) p).2.1
      curveM := fun w h p _ => (models_of_eq F w h _ (atSpace_datum F w h) p).2.2.1
      degM := fun w h p _ => (models_of_eq F w h _ (atSpace_datum F w h) p).2.2.2.1
      htMdl := fun w h p _ => (models_of_eq F w h _ (atSpace_datum F w h) p).2.2.2.2.1
      htCurve := fun w h p _ => (models_of_eq F w h _ (atSpace_datum F w h) p).2.2.2.2.2 }
  geo :=
    { yv := fun _ _ _ _ => rfl
      ybd := fun _ _ _ _ => HEq.rfl
      lw := fun _ _ _ _ _ => HEq.rfl }
  lev_κg := F.levPr_κg
end GlobalTheory.VarietyModelRecord
