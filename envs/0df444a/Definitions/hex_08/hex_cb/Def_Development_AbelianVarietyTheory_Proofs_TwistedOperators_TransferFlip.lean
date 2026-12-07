-- Prove2me | Definitions.hex_08.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TransferFlip
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_TransferFlip
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-07T19:57:39.085072+00:00
-- url     : https://prove2.me/theorems/08cbb231-374f-5a66-9b66-06312143493f
-- title:
--   Transfer Flip
-- statement:
--   Definitions and structural lemmas for Transfer Flip, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TransferFlip.lean

import Definitions.hex_21.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_TwistPlacesOffPrimeQZero
import Definitions.hex_e3.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeNonvanishing_Imports
import Definitions.hex_ee.hex_92.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCosetSameLocalCosetSetsOtherBaseLatticeStatement
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_ea.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ToricSymbols
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim
open Formalism.L2.Host (HChar)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RowEx
noncomputable section
namespace GlobalTheory.RowEx.Carry
open GlobalTheory.FunObj Matrix GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames ValuativeRel
open scoped TensorProduct nonZeroDivisors Pointwise
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
def SameD : Prop := ∀ {D : D7} {T T' : Type} {L : LevCh D T} {L' : LevCh D T'} {sc : Consts} (G : GridData L sc) (G' : GridData L' sc)
    (B : FunObj.Frames G) (B' : FunObj.Frames G') (ι : T' → T),
    IsSDFrame (Yc D 0) (L.βY 0) (L.ΛY 0) (D.host.g 0 * D.host.g 1) →
    IsSDFrame (Yc D 0) (L'.βY 0) (L'.ΛY 0) (D.host.g 0 * D.host.g 1) →
    L'.C = L.C → L'.Pg = L.Pg → (∀ t, L'.xiH t = L.xiH (ι t)) → (∀ t, L'.Q t = L.Q (ι t)) →
    G'.pl.v0 = G.pl.v0 → G'.pl.w = G.pl.w → G'.ch.chiH = G.ch.chiH →
    (∀ i, G'.sp.Vs (i + 1) 0 = G.sp.Vs (i + 1) 0) → (∀ i, HEq (B'.βs (i + 1) 0) (B.βs (i + 1) 0)) →
    ∀ Φ' : G'.Datum, ∃ Φ : G.Datum, ∀ t w, w ∈ FunObj.locPl G' t →
      FunObj.locGrid G' t w = FunObj.locGrid G (ι t) w ∧ HEq (FunObj.givenLevel G' t w) (FunObj.givenLevel G (ι t) w) ∧
      FunObj.cosExp G' w = FunObj.cosExp G w ∧ HEq (FunObj.givenStage t w B' Φ') (FunObj.givenStage (ι t) w B Φ)
def CosZero : Prop := ∀ {D : D7} {T T' : Type} {L : LevCh D T} {L' : LevCh D T'} {sc : Consts} (G : GridData L sc) (G' : GridData L' sc)
    (B : FunObj.Frames G) (B' : FunObj.Frames G'),
    IsSDFrame (Yc D 0) (L.βY 0) (L.ΛY 0) (D.host.g 0 * D.host.g 1) →
    IsSDFrame (Yc D 0) (L'.βY 0) (L'.ΛY 0) (D.host.g 0 * D.host.g 1) →
    G'.pl.v0 = G.pl.v0 → G'.pl.w = G.pl.w → G'.sp.Vs 1 0 = G.sp.Vs 1 0 → HEq (B'.βs 1 0) (B.βs 1 0) →
    ∀ (h : 0 < D.R.m) (κ' : G'.CosAt 0), ∃ κ : G.CosAt 0, ∀ (t : T') (t₀ : T) (w : Pl D.host.E),
      FunObj.cosetSet t w B' h κ' = FunObj.cosetSet t₀ w B h κ
def cosSetGen {D : D7} (w : Pl D.host.E) (X1 X0 : LSp D) (b1 : GL (Fin X1.sp.rank) (Formalism.IndefR.Lev.EAf D))
    (b0 : GL (Fin X0.sp.rank) (Formalism.IndefR.Lev.EAf D)) (e : ℕ) (𝔪 : Ideal (𝓞 D.host.E)) {n1 n0 : ℕ}
    (h1 : n1 = X1.sp.rank) (h0 : n0 = X0.sp.rank) (κ : Cos X1.lat X0.lat 𝔪) : Set (Matrix (Fin n1) (Fin n0) (Kw w)) :=
  {x | ∃ y : homLat X1.lat X0.lat, Cos.mk 𝔪 y = κ ∧
    x - ((((loc w b0)⁻¹).val * (y.1.map (algebraMap D.host.E (Kw w))) * (loc w b1).val).submatrix
      (Fin.cast h0) (Fin.cast h1))ᵀ ∈ matLat (Fin n1) (unifAt w ^ e • stdLat (Kw w) (Fin n0))}
abbrev gOf {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} (_ : Frames G) : GridData L sc := G
abbrev dOf {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} (_ : GridData L sc) : D7 := D
abbrev lOf {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} (_ : GridData L sc) : LevCh D T := L
end GlobalTheory.RowEx.Carry


