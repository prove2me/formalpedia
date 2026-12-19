-- Prove2me | Definitions.hex_d9.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonzeroIndexPlacesTransferAlongSameFiniteGroup
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonzeroIndexPlacesTransferAlongSameFiniteGroup
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-19T01:09:47.403594+00:00
-- url     : https://prove2.me/theorems/d9ee2f7a-7001-55a7-b991-32a97863f7d0
-- title:
--   Nonzero Index Places Transfer Along Same Finite Group
-- statement:
--   Definitions and structural lemmas for Nonzero Index Places Transfer Along Same Finite Group, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NonzeroIndexPlacesTransferAlongSameFiniteGroup.lean

import Mathlib
import Definitions.hex_39.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReplacementValuesBaseLevelTypePartsEq
import Definitions.hex_a9.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeIdempotentCoeffAcrossLayers
import Definitions.hex_d4.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SetUnipotentTranslate
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_ff.hex_dc.Thm_Formalism_HN_Rerealization_transfer
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_ee.hex_55.Thm_Formalism_L2_Col_GSD_PosH_good
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_2c.hex_d8.Thm_Formalism_L2_Col_SameAt_refl
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_54.hex_a6.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_good
import Theorems.hex_e9.hex_f8.Thm_Formalism_L2_Host_HChar_HasInfQ_div
import Theorems.hex_46.hex_8e.Thm_Formalism_L2_Host_HChar_HasInf_div
import Theorems.hex_82.hex_88.Thm_Formalism_L2_Host_HChar_ResEta_div
import Theorems.hex_96.hex_c9.Thm_Formalism_L2_NG_AlgWt_Iso_refl
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_75.hex_82.Thm_Formalism_L2_NG_IsoRep_refl
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_5e.hex_63.Thm_Formalism_LatticeBaseChangeAlt_LatticeIndexBis_core
import Theorems.hex_87.hex_2d.Thm_Formalism_SLP_P_transfer
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_32.hex_1a.Thm_GlobalTheory_EX_Pt_Same_refl
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_MemLoc_FixR_alg_eq
import Theorems.hex_9f.hex_83.Thm_GlobalTheory_MemLoc_PhiFix_alg_eq
import Theorems.hex_f8.hex_5e.Thm_GlobalTheory_Mem_Chr_HChar_HasInfQ_div
import Theorems.hex_e3.hex_2a.Thm_GlobalTheory_Mem_Chr_HChar_HasInf_div
import Theorems.hex_71.hex_25.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_div
import Theorems.hex_c3.hex_f7.Thm_GlobalTheory_Mem_R3_Tr_holds_tr
import Theorems.hex_c3.hex_a0.Thm_GlobalTheory_Mem_R3_Tr_levIs_tr
import Theorems.hex_91.hex_08.Thm_GlobalTheory_Mem_R3_Tr_pins_tr
import Theorems.hex_0f.hex_ab.Thm_GlobalTheory_Mem_R3_goodSet_iff
import Theorems.hex_28.hex_c0.Thm_GlobalTheory_Mem_Top_GrpTrue_typeIdempotent_coeff_across_layers
import Theorems.hex_f0.hex_b8.Thm_GlobalTheory_Mem_Top_TypesTrue_plGw_plEquiv
import Theorems.hex_9e.hex_77.Thm_GlobalTheory_Mem_Top_TypesTrue_typeIdempotent_coeff_across_layers
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links
open Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Lev Formalism.L2.Pj Formalism.L2.Host
open GlobalTheory.RealGeo GlobalTheory.Mem.Col2
namespace GlobalTheory.Mem.R3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Tr
variable {B : Base} {C : Cols B} {a b : Late B C} {px : PreX B.toPre} {I : ColIn B px} {hX : B.fields.Ok} {T : Top.TwDat B}
  {Wt : Set B.places.Pl}
def SameGrp.ofGrpTrue {f : Top.Fr B.toPre} (h : Top.GrpTrue a.N f) (h' : Top.GrpTrue b.N f) : SameGrp a b where
  e := Top.plEquiv a.N.naut b.N.naut
  pl := Top.TypesTrue.plGw_plEquiv h h'
  e0 g := (by with_unfolding_all exact ((h.typeIdempotent_coeff_across_layers h' g) :))
theorem LevOf.transfer (b : Late B C) {U : Set I.ι} {L : Links.LevCh a.D (TupU I U)} (h : LevOf a.st I U L) :
    LevOf b.st I U (levCh b L) :=
  ⟨levIs_tr b h.is, (by with_unfolding_all exact ((congrArg (chFr b) h.C) :)), (by with_unfolding_all exact (h.xiH :)), (by with_unfolding_all exact (h.Pg :)), (by with_unfolding_all exact (h.Q :)), (by with_unfolding_all exact (h.beta :))⟩
theorem GoodSet.transfer (s : SameGrp a b) {eR : Gc B px ≃* G0g a.D.nd} {Xg : Finset (Gc B px → B.LL)}
    (h : GoodSet a.st (px := px) eR Xg) : GoodSet b.st (px := px) (eR.trans s.iso) Xg := by
  have e : ∀ g, b.D.ntypes.e0.coeff ((eR.trans s.iso) g) = a.D.ntypes.e0.coeff (eR g) := fun g => s.e0 (eR g)
  obtain ⟨h1, h2⟩ := (goodSet_iff a.st (px := px) eR Xg).1 h
  refine (goodSet_iff b.st (px := px) _ Xg).2 ⟨fun χ => (h1 χ).trans (and_congr_right fun _ => ?_), fun g => (h2 g).trans (e g).symm⟩
  exact Eq.congr_left (Finset.sum_congr rfl fun g _ => congrArg (· * B.embLL (χ g)) (e g).symm)
def Dat.transfer (s : SameGrp a b) (z : Dat a.st I hX T Wt) : Dat b.st I hX T Wt :=
  @Dat.mk b.st px I hX T Wt
    (Xg := z.Xg)
    (tr := z.tr)
    (core := coreJ b z.core)
    (alg := (by with_unfolding_all exact ((Tr.alg (a := a) b z.alg) :)))
    (alg_eq := (by with_unfolding_all exact (z.alg_eq :)))
    (R := (by with_unfolding_all exact ((real3 (a := a) b z.R) :)))
    (cG := (by with_unfolding_all exact ((z.cG.trans s.iso) :)))
    (geo := (by with_unfolding_all exact ((geoHalf (a := a) b z.geo) :)))
    (pins := (by with_unfolding_all exact ((pins_tr (a := a) b s z.pins) :)))
    (lev := (by with_unfolding_all exact ((z.lev.transfer b) :)))
    (idG := (by with_unfolding_all exact (z.idG :)))
    (good := (by with_unfolding_all exact ((GoodSet.transfer s z.good) :)))
    (mu := (by with_unfolding_all exact (z.mu :)))
    (fieldValues_mem_fixedField := (by with_unfolding_all exact (z.fieldValues_mem_fixedField :)))
    (Ks_le := (by with_unfolding_all exact (z.Ks_le :)))
namespace Dat
variable (s : SameGrp a b) (z : Dat a.st I hX T Wt)
variable {z}
theorem holds_transfer (h : Holds z.R z.F) : Holds (z.transfer s).R (z.transfer s).F := (by with_unfolding_all exact ((holds_tr (a := a) b h) :))
end Dat
def Dat.transferTo {X : Stages} {px : PreX X.B.toPre} {I : ColIn X.B px} {hX : X.B.fields.Ok} {T : Top.TwDat X.B}
    {Wt : Set X.B.places.Pl} {W' : RowsRest X.B X.C} {V' : DivStage X.B X.C W'} {S' : SStage X.B X.C W'} {N' : NStage X.B X.C W'}
    {G' : GJStage X.B X.C} (s : SameGrp X.toLate ⟨W', V', S', N', G'⟩) (z : Dat X I hX T Wt) :
    Dat ⟨X.B, X.C, W', V', S', N', G'⟩ I hX T Wt :=
  Dat.transfer (a := X.toLate) s z
section Rows
variable {ix : C.Tup ≃ I.ι} {p0 : BaseLevelRowSide a.D}
def RowsAre.tr (c : Refill a) (r : RowsAre a.st I hX T Wt ix p0) : RowsAre c.to.st I hX T Wt ix (baseLevelRowSideTransport c p0) :=
  @RowsAre.mk c.to.st px I hX T Wt ix (baseLevelRowSideTransport c p0)
    (z := r.z.transfer c.same)
    (intersectionNumber_baseChange := Dat.holds_transfer c.same r.intersectionNumber_baseChange)
    (Y := (by with_unfolding_all exact ((read c r.Y) :)))
    (Z := (by with_unfolding_all exact ((readL c r.Z) :)))
    (tup_ix := (by with_unfolding_all exact (r.tup_ix :)))
namespace RowsAre
variable (c : Refill a) (r : RowsAre a.st I hX T Wt ix p0)
end RowsAre
def RowsAre.trSG (r : RowsAre a.st I hX T Wt ix p0) (S : SStage B C a.W) (G : GJStage B C) :
    RowsAre ⟨B, C, a.W, a.V, S, a.N, G⟩ I hX T Wt ix ((baseLevelRowSideTransport (Refill.ofSG a S G) p0)) :=
  (by with_unfolding_all exact ((r.tr (Refill.ofSG a S G)) :))
def RowsAre.trDiv (r : RowsAre a.st I hX T Wt ix p0) (L : ∀ u, Submodule (𝓞 B.LL) (a.V.div.Nu u).V) (h : B.Word → ℝ) :
    RowsAre (Refill.ofDiv a L h).to.st I hX T Wt ix (baseLevelRowSideTransport (Refill.ofDiv a L h) p0) :=
  r.tr (Refill.ofDiv a L h)
end Rows
example (a : Late B C) (g : G0g a.D.nd) : (SameGrp.ofN a.N a.V a.V a.S a.S a.G a.G).iso g = g := rfl
example (a : Late B C) : (Refill.ofSG a a.S a.G).to = a := rfl
example (s : SameGrp a b) (g : G0g a.D.nd) (k : Fin 2) (v : b.D.nd.PlG k) : s.iso g ⟨k, v⟩ = g ⟨k, (s.e k).symm v⟩ := rfl
example (s : SameGrp a b) (z : Dat a.st I hX T Wt) : ((z.transfer s).transfer s.symm).R.twPl = z.R.twPl :=
  (by with_unfolding_all exact ((Eq.refl z.R.twPl) :))
end GlobalTheory.Mem.R3
end


