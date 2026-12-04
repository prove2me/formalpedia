-- Prove2me | Definitions.hex_01.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicPackage
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicPackage
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T00:59:36.928632+00:00
-- url     : https://prove2.me/theorems/015d58a0-c87a-53da-b084-07521cbaae09
-- title:
--   Exists Padic Package
-- statement:
--   Definitions and structural lemmas for Exists Padic Package, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPadicPackage.lean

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
import Definitions.hex_3c.hex_4b.Def_Formalism_LocalToGlobal_LatticeGeometry_Inhabited
import Definitions.hex_60.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubRkOfPsiOfEqRkOfCEmb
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
namespace GlobalTheory
def provisionalPadPkg (D : D7) (N j : ℕ) (hj : j ≤ N) (Comp : Type)
    (jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)) :
    PadPkg D N j Comp jC ngJunk where
  loc := fun p => junkLocalData D N j p
  ex := fun p => exJunk D N j p
  locB := fun p hp => junkLocB D N j p hp
  pbKF := fun _ _ k => Empty.elim k
  levIn := fun _ => True
  Xg := Empty
  bc := fun _ Z => Z.elim
  DivG := fun Z => Z.elim
  effD := @fun Z _ => Z.elim
  noVertD := @fun Z _ => Z.elim
  posBdD := @fun Z _ => Z.elim
  ampleOnAbelianBase := fun Z _ _ => Z.elim
  Met := Empty
  nefFibM := fun M => M.elim
  ampleGen := fun M => M.elim
  limRA := fun M => M.elim
  Mp := fun _ _ => PUnit
  md := fun p _ la _ => trivialAdmissibleModel D p (jC p la) N j hj
  CurveM := fun _ _ _ => Empty
  degM := fun _ _ _ c => c.elim
  htMdl := fun _ _ => PUnit.unit
  Pt := Empty
  compPt := fun y => y.elim
  phiDR := fun _ y => y.elim
  phiMod := fun _ y => y.elim
  phiFr := fun _ y => y.elim
  phiFr_unram := fun _ y => y.elim
  normDetT := fun _ _ y => y.elim
  normDetH := fun _ _ y => y.elim
  htDetT := fun _ _ _ => 0
  arDeg := fun _ _ => 0
  arDeg_homog := fun _ _ _ _ _ _ => rfl
  arMix := fun _ _ _ => 0
  arMix_HT := fun _ _ _ _ => rfl
  arMix_DR := fun _ _ _ _ => rfl
end GlobalTheory


