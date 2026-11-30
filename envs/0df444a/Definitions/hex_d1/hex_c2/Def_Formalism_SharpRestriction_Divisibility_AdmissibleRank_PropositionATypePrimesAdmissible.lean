-- Prove2me | Definitions.hex_d1.hex_c2.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_PropositionATypePrimesAdmissible
-- name    : Formalism_SharpRestriction_Divisibility_AdmissibleRank_PropositionATypePrimesAdmissible
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T15:26:17.749107+00:00
-- url     : https://prove2.me/theorems/d1c2e248-0804-5591-baee-3af1548044ba
-- title:
--   Proposition AType Primes Admissible
-- statement:
--   Definitions and structural lemmas for Proposition AType Primes Admissible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/PropositionATypePrimesAdmissible.lean

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_9a.hex_67.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_NoBoundaryComponentOfAbelianAtGenericPoints
import Definitions.hex_69.hex_c7.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_CutDivD
import Definitions.hex_dc.hex_85.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_CutKapD
import Definitions.hex_c5.hex_fc.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_RankInputBounds
import Definitions.hex_54.hex_ea.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_GeometricGenericity
import Definitions.hex_38.hex_2f.Def_Formalism_SharpRestriction_Divisibility_IsotypicCorollary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.DIV
open Formalism.BasicNotions Formalism.MainNotions
section P18rec
variable (D : D7) (L : SizeData₂ D) {nch : NChoice D} (X : LiftErrorLocal.Loc D nch)
end P18rec
section PDV08rec
variable (D : D7) (L : SizeData₂ D) {nch : NChoice D} (X : LiftErrorLocal.Loc D nch) (Z : ThetaNormsAndLinks.Loc8 X)
def ThetaNormLinkHypotheses (H : WeightAlgebra.KHyp) (C2 A2 CR CT CRd : ℝ) : Prop :=
  ThetaNormsAndLinks.admissible_unitary_of_inputs D X Z ∧ ThetaNormsAndLinks.SandwichExists D X ∧ ThetaNormsAndLinks.CharacterRankDiscriminant D X CRd ∧ ThetaNormsAndLinks.MirabolicIndexCond D ∧
    (ThetaNormsAndLinks.admR D nch ∧ ThetaNormsAndLinks.admG2 D ∧ ThetaNormsAndLinks.BadRowShareBound D L nch ∧ ThetaNormsAndLinks.EqualGoodMultiplicities D nch ∧ ThetaNormsAndLinks.SupLatticeGroupStable D) ∧ ThetaNormsAndLinks.SupSpansPsiPart D ∧
    (ThetaNormsAndLinks.AdditiveCharacterIntegrality D X ∧ ThetaNormsAndLinks.ScalingIntegrality D X ∧ ThetaNormsAndLinks.CrudeIntegrality D X ∧ ThetaNormsAndLinks.ThetaLevelPrimeIntegrality D X) ∧
    (ThetaNormsAndLinks.admT4 D X ∧ ThetaNormsAndLinks.NormDecompositionCond D X Z ∧ ThetaNormsAndLinks.ThetaKGroupStable D X Z ∧ ThetaNormsAndLinks.ThetaKEquivariantData D X Z ∧ ThetaNormsAndLinks.WeightGeneratorsInLattice D X) ∧
    (ThetaNormsAndLinks.RunColumnChoices D X ∧ ThetaNormsAndLinks.ScalarSizeConditions D L X H C2 A2 CR CT CRd ∧ ThetaNormsAndLinks.FurtherSizeConditions D L X H C2 A2 CR ∧ ThetaNormsAndLinks.GlobalScalarBounds D L X H ∧
      ThetaNormsAndLinks.RegularityOffTypePrimes D L X H)
end PDV08rec
section P18parts
variable {D : D7} {nch : NChoice D} (X : LiftErrorLocal.Loc D nch)
def UnitClauseAtBaseTuple : Prop := ∀ i0 w, LiftErrorLocal.Over D i0 w → ∀ j ∈ LiftErrorLocal.lifts D, ∀ b : Bool,
  IntegralHeckeForms.eThPMt D.nexp (nch.twI w) j b (nch.k' w) ∅ 1 ≤ LiftErrorLocal.twistV0Submodule D nch w j b ∧
    (D.what₂.Ij D.what₂.muStar j (LiftErrorLocal.plS nch w b) : ℝ) ≤ (D.what₂.places.ramIdx (LiftErrorLocal.plS nch w b) : ℝ) * X.IsgBase w j b
def TwistedIndexBound (D : D7) : Prop := ∀ i0 w, LiftErrorLocal.Over D i0 w → ∀ j ∈ LiftErrorLocal.lifts D, TwistedAt D w →
  (D.what₂.jw (D.what₂.muTw w) j w : ℝ) ≤ (D.what₂.places.ramIdx w : ℝ) * (D.what₂.etaJ j w : ℝ)
end P18parts
structure Trip (D : D7) where
  B : WeightFamilies.Prov D
  P : ModuliIntegralCharts.Prov D
  W : WeightAlgebra.Prov D B P
def tripOf {D : D7} {nch : NChoice D} (X : LiftErrorLocal.Loc D nch) : Trip D := ⟨X.B, X.P6, X.W⟩
section Fam
variable {eps : ℝ} (Fm : FamP eps)
  (XF : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), LiftErrorLocal.Loc (Fm.D x i) (Fm.ex x hx i).nch)
variable (ZF : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), ThetaNormsAndLinks.Loc8 (XF x hx i))
end Fam
section ChainF
variable {eps : ℝ} (Fm : FamP eps)
variable (XF : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), LiftErrorLocal.Loc (Fm.D x i) (Fm.ex x hx i).nch)
  (ZF : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), ThetaNormsAndLinks.Loc8 (XF x hx i))
  (YF : BoundaryLocalData.ProvF Fm (fun x hx i => (XF x hx i).P6))
structure LvG (Ob : WeightFamilies.ObjClass) (O8 : WeightAlgebra.ObjClass) (O18 : LiftErrorLocal.ObjClass) (K : WeightAlgebra.KAdm) (H : WeightAlgebra.KHyp)
    (C2h A2 CR CRd : ℝ) : Prop where
  ob : ∀ x hx i, Ob (Fm.L x i) (XF x hx i).B
  o8 : ∀ x hx i, O8 (Fm.L x i) (XF x hx i).B (XF x hx i).P6 (XF x hx i).W
  o18 : ∀ x hx i, O18 (Fm.L x i) (Fm.ex x hx i).nch (XF x hx i)
  a14 : ∃ x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x,
      WeightAlgebra.adm2 (Fm.L x i) (XF x hx i).W H.CA H.C1 H.A1 K.CG K.AG ∧
      WeightAlgebra.adm3 (Fm.L x i) (XF x hx i).W H.CA K.Cf K.Af ∧
      WeightAlgebra.ArchimedeanSignatureMatching (Fm.L x i) (XF x hx i).W H.CA H.C1 H.A1 K.CW K.AW
  b1 : WeightFamilies.familyUnitInput Fm (fun x hx i => (XF x hx i).B)
  b3 : WeightFamilies.FamilyAdmittedLemmaThree Fm (fun x hx i => (XF x hx i).B)
  bB : WeightFamilies.TransferenceTheoremCond
  bC : WeightFamilies.ChowlaSelbergFamily Fm
  a66 : BoundaryLocalData.AdmFx Fm (fun x hx i => (XF x hx i).P6) YF
  lv : ∃ x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x,
      ThetaNormLinkHypotheses (Fm.D x i) (Fm.L x i) (XF x hx i) (ZF x hx i) H C2h A2 CR (Fm.Ct + 1) CRd
  a79 : ∃ x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x,
      UnitClauseAtBaseTuple (XF x hx i) ∧ TwistedIndexBound (Fm.D x i) ∧ LiftErrorLocal.adm9 (Fm.D x i) (XF x hx i)
  aU : ∃ x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x, ∀ w, TwistedAt (Fm.D x i) w → PDVN.UAt (XF x hx i) w
  aTG : ∃ x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x, TwGoodAt (Fm.D x i) (Fm.ex x hx i).nch (XF x hx i).I
  a12 : ∃ x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x, N.LocsCoverTw (Fm.D x i)
end ChainF
abbrev gK (sb : WeightFamilies.Sel) (K0 : WeightAlgebra.KAdm) : WeightAlgebra.KAdm := { K0 with CL := sb.C K0.CG K0.AG, AL := sb.A K0.CG K0.AG }
abbrev gCq (sb : WeightFamilies.Sel) (s8 : WeightAlgebra.Sel) (K0 : WeightAlgebra.KAdm) (H : WeightAlgebra.KHyp) : ℝ :=
  sb.Cc K0.CG K0.AG K0.CRm H.CK (s8.Ch (gK sb K0) H) (s8.Ah (gK sb K0).deg H.deg)
abbrev gAq (sb : WeightFamilies.Sel) (s8 : WeightAlgebra.Sel) (K0 : WeightAlgebra.KAdm) (H : WeightAlgebra.KHyp) : ℝ :=
  sb.Ac K0.CG K0.AG K0.CRm H.CK (s8.Ch (gK sb K0) H) (s8.Ah (gK sb K0).deg H.deg)
abbrev rankConstantOfSelection (sb : WeightFamilies.Sel) (s8 : WeightAlgebra.Sel) (K0 : WeightAlgebra.KAdm) (H : WeightAlgebra.KHyp) : ℝ :=
  s8.C2 (gK sb K0) H (gCq sb s8 K0 H) (gAq sb s8 K0 H)
abbrev rankExponentOfSelection (sb : WeightFamilies.Sel) (s8 : WeightAlgebra.Sel) (K0 : WeightAlgebra.KAdm) (H : WeightAlgebra.KHyp) : ℝ :=
  s8.A2 (gK sb K0).deg H.deg (gAq sb s8 K0 H)
abbrev gCR (sb : WeightFamilies.Sel) (s8 : WeightAlgebra.Sel) (K0 : WeightAlgebra.KAdm) (H : WeightAlgebra.KHyp) : ℝ :=
  s8.CR (gK sb K0).deg H.deg (gAq sb s8 K0 H)
section ON
variable {D : D7} {CH : NChoice D} {Xd : DivX D}
def ONIn (L : SizeData₂ D) (O : PDVN.ONObj D CH Xd) (H : WeightAlgebra.KHyp) (C2 A2 CR CT CRd C6 CA : ℝ) : Prop :=
  (WeightAlgebra.Conclusion1 L O.X.W H C2 A2 CR CT ∧ LiftErrorLocal.LemmaBWeightBound D O.X CRd ∧ ThetaNormsAndLinks.RunConditions D L O.X H C2 A2 CR CT CRd) ∧
  (WeightAlgebra.Conclusion1 L O.X'.W H C2 A2 CR CT ∧ LiftErrorLocal.LemmaBWeightBound D O.X' CRd ∧ ThetaNormsAndLinks.WeightGeneratorsInLattice D O.X' ∧ ThetaNormsAndLinks.RunConditions D L O.X' H C2 A2 CR CT CRd) ∧
  (LiftErrorLocal.ConjugationNormInvariance D L O.X CA ∧ ThetaNormsAndLinks.LinkConditions D O.X) ∧
  (ThetaNormsAndLinks.AtEveryPlace D O.X ∧ ThetaNormsAndLinks.LinkLatticesEveryPlace D O.X') ∧
  (CartierLocalBounds.Conclusion5 D Xd O.X.P6 O.c6 C6 ∧ CartierLocalBounds.Conclusion5 D Xd O.X'.P6 O.c6' C6)
def ONLv (L : SizeData₂ D) (O : PDVN.ONObj D CH Xd) (C6 Cd Cs : ℝ) : Prop :=
  L.FDef ∧ PDVN.unitBoundAtTwistedPlaces O ∧ PDVN.DepthFromContent L O C6 Cd ∧ PDVN.TypePrimeSizeConds L O Cs ∧ PDVN.TwistedPlacesCover D
end ON
section ONF
variable {eps : ℝ} (Fm : FamP eps) (OF : PDVN.ONObjF Fm)
end ONF
section ONchain
variable {eps : ℝ} (Fm : FamP eps)
variable (OF : PDVN.ONObjF Fm)
end ONchain
section ONstmts
variable {eps : ℝ} (Fm : FamP eps) (OF : PDVN.ONObjF Fm)
end ONstmts
end Formalism.MainNotions.DIV
end


