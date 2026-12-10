-- Prove2me | Definitions.hex_83.hex_53.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReadPk
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReadPk
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T12:35:23.93077+00:00
-- url     : https://prove2.me/theorems/8353326d-8b0c-5328-85ec-63c290228d66
-- title:
--   Read Pk
-- statement:
--   Definitions and structural lemmas for Read Pk, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ReadPk.lean

import Mathlib
import Definitions.hex_16.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RowsRestWordColumnUnitBaseTupleAlt
import Definitions.hex_0b.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RealIoX
import Definitions.hex_f0.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonzeroPlacesOverPrimes
import Definitions.hex_d7.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MovedReadingSameMapsBaseReadingAgrees
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_6c.hex_4d.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_zero
import Theorems.hex_3c.hex_3a.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_zero
import Theorems.hex_c6.hex_0f.Thm_Formalism_GM_leadingTermLemmas_core
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_75.hex_0b.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Branch_core
import Theorems.hex_97.hex_5e.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_SpanImageLemmas_basis
import Theorems.hex_3c.hex_5a.Thm_Formalism_L2_Col_CoordAt_zero
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_78.hex_e0.Thm_Formalism_L2_Col_FunAt_zero
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_61.hex_14.Thm_Formalism_L2_Col_LinOn_zero
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_25.hex_38.Thm_Formalism_L2_DIV_QLocJoint_div
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_ce.hex_09.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_Herm4_iso
import Theorems.hex_cb.hex_f5.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_basis
import Theorems.hex_a1.hex_72.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_div
import Theorems.hex_e6.hex_f9.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_iso
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e9.hex_f8.Thm_Formalism_L2_Host_HChar_HasInfQ_div
import Theorems.hex_46.hex_8e.Thm_Formalism_L2_Host_HChar_HasInf_div
import Theorems.hex_82.hex_88.Thm_Formalism_L2_Host_HChar_ResEta_div
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_4f.hex_95.Thm_Formalism_L2_Ker_IntOff_zero
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_5a.hex_39.Thm_Formalism_L2_Th1_F_EtaEis_core
import Theorems.hex_e4.hex_f4.Thm_Formalism_L2_Th1_F_ThreeTermRelation_core
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_5e.hex_63.Thm_Formalism_LatticeBaseChangeAlt_LatticeIndexBis_core
import Theorems.hex_1f.hex_9b.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_zero
import Theorems.hex_99.hex_90.Thm_Formalism_MainNotions_G_Joints_HomD_zero
import Theorems.hex_0a.hex_70.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_zero
import Theorems.hex_06.hex_0e.Thm_Formalism_MainNotions_G_symbolGeneratorData_core
import Theorems.hex_61.hex_4f.Thm_Formalism_MainNotions_LemmaBAlt_B2_Ord_zero
import Theorems.hex_5d.hex_1b.Thm_Formalism_MainNotions_LemmaBAlt_HomD_zero
import Theorems.hex_2c.hex_fa.Thm_Formalism_MainNotions_OrbitPlaces_VGe_zero
import Theorems.hex_4a.hex_d4.Thm_Formalism_MainNotions_PlaneGram_CostOK_zero
import Theorems.hex_61.hex_ce.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_zero
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_d8.hex_70.Thm_GlobalTheory_Cartier_SecMaps_on
import Theorems.hex_2c.hex_d4.Thm_GlobalTheory_DatumLaw_IsMul_div
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_92.hex_a2.Thm_GlobalTheory_JetConj_JetRel_zero
import Theorems.hex_f8.hex_5e.Thm_GlobalTheory_Mem_Chr_HChar_HasInfQ_div
import Theorems.hex_e3.hex_2a.Thm_GlobalTheory_Mem_Chr_HChar_HasInf_div
import Theorems.hex_71.hex_25.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_div
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_76.hex_74.Thm_GlobalTheory_QNormal_IntV_zero
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_75.hex_84.Thm_GlobalTheory_QuadSymbol_NormIndex_core
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_ad.hex_87.Thm_GlobalTheory_ThetaConj_CjF_zero
import Theorems.hex_3f.hex_0c.Thm_PI_TwistedEisensteinNonvanishing_W_core
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
import Theorems.hex_d1.hex_4d.Thm_UpperTheory_MUQ_num
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3.Tr
namespace GlobalTheory.Mem.R3.Rw
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
section Tr
variable {B : Base} {C : Cols B} {a : Late B C} (b : Late B C) {G : Type} [Group G] [Fintype G] {Pl0 T : Type}
  {Ks : Type} [Field Ks] [NumberField Ks] [iK : Algebra Ks a.D.what₂.LL] {A : FamIn a.D.what₂.LL G Pl0 T a.D.R.m}
abbrev HdB (R : RealDat a.D A Ks) : Type := @Hd b.D G _ _ Pl0 T (famM b A) Ks _ _ (alg b iK) (real b R)
structure Same {R : RealDat a.D A Ks} (y : Hd R) (y' : HdB b R) : Prop where
  tup : letI := alg b iK; HEq y'.tup y.tup
  tupT : letI := alg b iK; HEq y'.tupT y.tupT
  PY : letI := alg b iK; HEq y'.PY.ψ y.PY.ψ
  PW : letI := alg b iK; HEq (fun i => (y'.PW i).ψ) fun i => (y.PW i).ψ
end Tr
section Univ
variable (X : Stages) {px : PreX X.B.toPre} (I : ColIn X.B px) (hX : X.B.fields.Ok) (Xg : Finset (Gc X.B px → X.B.LL)) (tr : TrI X.B px)
def mAU (b : Bool) (a : I.ι) : Mat1 X.toD7.what₂.LL (Gc X.B px) :=
  rMat (D := X.toD7) (famR X I hX Set.univ Xg tr).A (levP (face0 X I hX Set.univ Xg tr).lv2 b).1
    (levP (face0 X I hX Set.univ Xg tr).lv2 b).2 (tAll I a)
def mLU (a : I.ι) (j : ℕ) : Mat1 X.toD7.what₂.LL (Gc X.B px) :=
  if h : 1 ≤ j ∧ j ≤ X.toD7.R.m then
    lMat (D := X.toD7) (famR X I hX Set.univ Xg tr).A (face0 X I hX Set.univ Xg tr).lv2.P0 (face0 X I hX Set.univ Xg tr).lv2.ψ0
      ⟨j - 1, by omega⟩ (tAll I a)
  else Mat1.zero _ _
end Univ
variable {B : Base} {f : Fr B.toPre} {T : TwDat B} (w : ColW B f T)
structure PerT (Z : w.Lt) (hX : B.fields.Ok) (Xg : Finset (Gc B w.px → B.LL)) (tr : TrI B w.px) (p : PkB B w.C (Gc B w.px))
    (j : ∀ a : w.I.ι, (Fin (mAU (w.st Z) w.I hX Xg tr true a).n → B.LL) → (p.sA true a).A.T) (d : PerD p) : Type where
  e : ∀ a : w.C.Tup, Df.MtCx w.I a ≃ₗ[ℂ] (p.sA true a).A.T
  ref : ∀ u F, Df.SameForm w.I w.l u w.I.mu0 F ((d.e0 u).symm (e w.C.mu0 F))
  tw : ∀ u (a : w.C.Tup) F, Df.SameForm w.I w.l u a F ((d.eT u a).symm (e a F))
  crd : ∀ (a : w.C.Tup) y, IsCrd w.I hX a (e a)
    (rowForm (D := (w.st Z).toD7) (famR (w.st Z) w.I hX Set.univ Xg tr).A (lev1 w.I) (chr1 w.I) (tAll w.I a) y) (j a y)
variable {w} in

def CoreP {Z : w.Lt} {hX : B.fields.Ok} {Wt : Set B.places.Pl} (z : Dat (w.st Z) w.I hX T Wt) : Prop :=
  Formalism.L2.Pj.LawsCore z.core.toCore ∧ z.core.Q.Canon ∧ (∀ j, 1 ≤ (z.core.Q.Dw j).p + (z.core.Q.Dw j).q) ∧ z.core.pb = f.P.pb
open Classical in

structure MuW (Wt : Set B.places.Pl) (W : RowsRest B w.C) : Prop where
  tw : ∀ v, w.I.xi (W.muTw v) = T.xiTw f v
  on : ∀ v, v ∈ Wt → W.muAt v = W.muTw v
  off : ∀ v, v ∉ Wt → W.muAt v = w.C.mu0
set_option genInjectivity false in
set_option genSizeOfSpec false in
set_option maxHeartbeats 2000000 in

structure RowPk {Z₀ : w.Lt} {hX : B.fields.Ok} {Wt : Set B.places.Pl} (z : Dat (w.st Z₀) w.I hX T Wt) : Type 1 where
  y : Hd z.R.toRealDat
  tup : ∀ t, y.tup t = ixOf w.I (usedOf w.I T Wt) t
  p : PkB B w.C (Gc B w.px)
  t : PkT z.F y (mAU (w.st Z₀) w.I hX z.Xg z.tr) p
  mL : ∀ a j, p.mL a j = mLU (w.st Z₀) w.I hX z.Xg z.tr a j
  e : PerD p
  per : PerT w Z₀ hX z.Xg z.tr p (fun a x => (t.tA true a).j x) e
  W₀ : RowsRest B w.C
  mu : MuW w Wt W₀
  sha : GlobalTheory.MemN.ShaOK B.toPre W₀.shaLen
  n : Nums p W₀
  kap : ∀ η hη V S N G, DV.KapDef (assemble B w.C (p.what₂ e W₀ n η hη) V S N G)
  num : ∀ η hη V S N G, NumOK (assemble B w.C (p.what₂ e W₀ n η hη) V S N G)
variable {w} {Z₀ : w.Lt} {hX : B.fields.Ok} {Wt : Set B.places.Pl} {z₀ : Dat (w.st Z₀) w.I hX T Wt} (q : RowPk w z₀)
abbrev RowPk.W (η : ℕ → B.places.Pl → ℚ) (hη : ∀ j v, 0 ≤ η j v) : RowsRest B w.C := q.p.what₂ q.e q.W₀ q.n η hη
def RowPk.eta (_q : RowPk w z₀) : ℕ → B.places.Pl → ℚ := etaOf z₀.R z₀.F
structure RowPk.Over : Type 1 where
  η : ℕ → B.places.Pl → ℚ
  hη : ∀ j v, 0 ≤ η j v
  V : DivStage B w.C (q.W η hη)
  S : SStage B w.C (q.W η hη)
  N : NStage B w.C (q.W η hη)
  G : GJStage B w.C
variable {q}
abbrev RowPk.Over.Z (o : q.Over) : w.Lt := ⟨q.W o.η o.hη, o.V, o.S, o.N, o.G⟩
def StdIso (X : Stages) (px : PreX X.B.toPre) (eR : Gc X.B px ≃* G0g X.toD7.nd) : Prop :=
  ∃ (plg : (Σ k : Fin 2, X.toD7.nd.PlG k) ≃ (X.B.primes px).vGs)
    (iso : ∀ kv : (Σ k : Fin 2, X.toD7.nd.PlG k), ZMod (X.toD7.host.g kv.1) ≃+* kP (plg kv).1),
    (∀ kv, ((plg kv).1 : Pl X.toD7.host.E) = X.toD7.naut.plGw kv.1 kv.2) ∧
    ∀ g kv, g (plg kv) = Formalism.UG.bc (iso kv : ZMod (X.toD7.host.g kv.1) →+* kP (plg kv).1) (eR g kv)
structure RowPk.Over.Fits (o : q.Over) : Prop where
  div : DivIs q.p o.V
  grp : GrpTrue o.N f
  grpAt : GrpAt (w.st o.Z) w.I
  cen : ∀ eR, StdIso (w.st o.Z) w.px eR → CenIs q.p o.N eR
structure Side0 (o : q.Over) : Type 1 where
  cen : ∀ μ, Subalgebra.center ℂ (MonoidAlgebra ℂ (G0g (w.D o.Z).nd)) →ₐ[ℂ] Module.End ℂ (q.p.sA false μ).A.T
  tie : ∀ μ, (q.p.sA false μ).e = (open Classical in
    if h : (w.D o.Z).ntypes.e0 ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (G0g (w.D o.Z).nd)) then cen μ ⟨(w.D o.Z).ntypes.e0, h⟩ else 0)
  is : ∀ eR, StdIso (w.st o.Z) w.px eR → ∀ μ (c : Subalgebra.center ℂ (MonoidAlgebra ℂ (G0g (w.D o.Z).nd)))
    (c' : Subalgebra.center ℂ (MonoidAlgebra ℂ (Gc B w.px))),
    (∀ g, (c' : MonoidAlgebra ℂ (Gc B w.px)).coeff g = (c : MonoidAlgebra ℂ (G0g (w.D o.Z).nd)).coeff (eR g)) →
      ∀ x, cen μ c x = (q.p.sA false μ).act c' x
  RR : HLat B.LL
  frames : ∀ v, IsUnit (RR.X v).det
  jEE : RR.V →ₛₗ[B.embLL] (q.p.ch false).EE.T
  basis : LinearIndependent ℂ (fun i => jEE (RR.b i)) ∧ Submodule.span ℂ (Set.range (fun i => jEE (RR.b i))) = ⊤
  norm : ∀ x : RR.V, Formalism.HermitianLatticesTheory.normAt RR.b RR.X (InfinitePlace.mk B.embLL) x = ‖jEE x‖
@[reducible] def Side0.p0 {o : q.Over} (s : Side0 o) : BaseLevelRowSide (w.D o.Z) :=
  ⟨{ Amb := fun μ => (q.p.sA false μ).A.T
     instAmb := fun μ => (q.p.sA false μ).A.nacg
     instAmbi := fun μ => (q.p.sA false μ).A.ips
     instAmbf := fun μ => (q.p.sA false μ).A.fd
     Mult := fun μ j => ((q.p.ch false).Mult μ j).T
     instMult := fun μ j => ((q.p.ch false).Mult μ j).nacg
     instMulti := fun μ j => ((q.p.ch false).Mult μ j).ips
     instMultf := fun μ j => ((q.p.ch false).Mult μ j).fd
     multZero := (q.p.ch false).multZero
     multTop := (q.p.ch false).multTop
     io := (q.p.ch false).io
     Mtilde := fun μ => (q.p.sA false μ).lat
     cen := s.cen
     eOp := fun μ => (q.p.sA false μ).e
     eOp_idem := fun μ => (q.p.sA false μ).idem
     eOp_sa := fun μ => (q.p.sA false μ).sa
     eOp_tie := s.tie
     RR := s.RR
     RR_frames := s.frames
     jEE := s.jEE
     jEE_basis := s.basis
     jEE_norm := s.norm }⟩
set_option genInjectivity false in
set_option genSizeOfSpec false in
set_option maxHeartbeats 4000000 in

structure Moved (o : q.Over) : Type 1 where
  z : Dat (w.st o.Z) w.I hX T Wt
  intersectionNumber_baseChange : Holds z.R z.F
  exAt : z.R.toRealDat.ExAt
  inGeo : GlobalTheory.RealGeo.InGeo z.geo
  Xg : z.Xg = z₀.Xg
  tr : z.tr = z₀.tr
  core : CoreP z₀ → CoreP z
  eta : ∀ j v, etaOf z.R z.F j v = q.eta j v
  W1 : ∀ F0, z.W1 F0 = z₀.W1 F0
  y : Hd z.R.toRealDat
  tup : ∀ t, y.tup t = ixOf w.I (usedOf w.I T Wt) t
  t : PkT z.F y (mAU (w.st o.Z) w.I hX z.Xg z.tr) q.p
  tA : ∀ b a, HEq (t.tA b a).j (q.t.tA b a).j
set_option genInjectivity false in
set_option genSizeOfSpec false in
set_option maxHeartbeats 4000000 in

structure ReadPk {o : q.Over} (m : Moved o) (s : Side0 o) : Type 1 where
  Y : Read m.z.R.toRealDat m.z.F.lv2 s.p0
  Z : RationalReadingWithoutCongruence m.z.R m.z.F s.p0 Y
  tup : Y.tup = m.y.tup
  tupT : Y.tupT = m.y.tupT
  PY : Y.PY = m.y.PY
  PW : Y.PW = m.y.PW
  jA : ∀ t, HEq (Y.jA t) ((m.t.tA true (m.y.tup t)).cast (m.t.hA true t)).j
  jA0 : ∀ t, HEq (Y.jA0 t) ((m.t.tA false (m.y.tup t)).cast (m.t.hA false t)).j
  eMt : ∀ (i : Fin (w.D o.Z).R.m) t x, HEq (Y.eMt i t x) x
end GlobalTheory.Mem.R3.Rw
end


