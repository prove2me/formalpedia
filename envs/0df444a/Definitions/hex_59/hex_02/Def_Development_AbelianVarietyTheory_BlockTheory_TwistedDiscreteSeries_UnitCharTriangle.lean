-- Prove2me | Definitions.hex_59.hex_02.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_UnitCharTriangle
-- name    : Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_UnitCharTriangle
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T20:50:37.316148+00:00
-- url     : https://prove2.me/theorems/5902823b-d5dc-5dd0-a5be-2b47762ddd5c
-- title:
--   Unit Char Triangle
-- statement:
--   Definitions and structural lemmas for Unit Char Triangle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/UnitCharTriangle.lean

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_11.hex_52.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NodeYPredEqChainVertexAtRowZeroLast
import Definitions.hex_d5.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EntireEqOfHalfPlane
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped Pointwise TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle
open GlobalTheory.Grid
variable {D : D7}
def InId (I : Ideal (𝓞 D.host.E)) (z : Lev.EAf D) : Prop :=
  ∃ h : z ∈ Formalism.L2.Herm.intAf D.host.F D.host.E, (⟨z, h⟩ : Formalism.L2.Herm.intAf D.host.F D.host.E) ∈ idS D.host.F I
def IsUnitDet (e : AE D) {k : ℕ} (N : Matrix (Fin k) (Fin k) (Lev.EAf D)) (x : (AE D)ˣ) : Prop :=
  infPart D (x : AE D) = 1 ∧ toEAf D (x : AE D) = 1 - toEAf D e + toEAf D e * N.det ∧
    toEAf D ((x⁻¹ : (AE D)ˣ) : AE D) ∈ Formalism.L2.Herm.intAf D.host.F D.host.E
open Classical in

def unitChar (ν : (AE D)ˣ →* Circle) (e : AE D) {k : ℕ} (N : Matrix (Fin k) (Fin k) (Lev.EAf D)) : ℂ :=
  if h : ∃ x, IsUnitDet e N x then (((ν h.choose)⁻¹ : Circle) : ℂ) else 0
def rightBlock {κ : Type} [Zero κ] {k d : ℕ} (a : ℕ) (Y : Matrix (Fin k) (Fin d) κ) : Matrix (Fin k) (Fin k) κ :=
  fun i j => if h : a + j.1 < d then Y i ⟨a + j.1, h⟩ else 0
open Classical in

def stdFst (ν : (AE D)ˣ →* Circle) (e : AE D) (I : Ideal (𝓞 D.host.E)) (A WW : HSp D) (βA : GL (Fin A.rank) (Lev.EAf D))
    (βW : GL (Fin WW.rank) (Lev.EAf D)) (x : WO A WW) : ℂ :=
  if IsHalf e x ∧ IsIntM (frMapO A WW βA βW x) ∧ ∀ i j, A.rank ≤ i.1 → InId I (frMapO A WW βA βW x i j) then
    unitChar ν e (topL A.rank (frMapO A WW βA βW x))
  else 0
def dualCoord (A' WW : HSp D) (βA' : GL (Fin A'.rank) (Lev.EAf D)) (βW : GL (Fin WW.rank) (Lev.EAf D)) (y : WO A' WW) :
    Matrix (Fin A'.rank) (Fin WW.rank) (Lev.EAf D) :=
  eToEAf D D.host.xi0 • frMapAdj A' WW βA' βW y
open Classical in

def stdSnd (ν : (AE D)ˣ →* Circle) (e : AE D) (I : Ideal (𝓞 D.host.E)) (a : ℕ) (A' WW : HSp D)
    (βA' : GL (Fin A'.rank) (Lev.EAf D)) (βW : GL (Fin WW.rank) (Lev.EAf D)) (y : WO A' WW) : ℂ :=
  if IsHalf (cA D e) y ∧ IsIntM (dualCoord A' WW βA' βW y) ∧ ∀ i j, j.1 < a → InId I (dualCoord A' WW βA' βW y i j) then
    unitChar ν e (rightBlock a (dualCoord A' WW βA' βW y))
  else 0
structure Rig (V : HSp D) where

  Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)

  β : GL (Fin V.rank) (Lev.EAf D)

  s : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ

  B : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ
def Rig.Is {V : HSp D} (r : Rig V) : Prop :=
  IsSelfDualC V r.Λ ∧ Formalism.L2.DIV.IsFrame r.β r.Λ ∧
    ∀ τ, IsCartanInv (gramAt D V τ) (r.s τ) ∧ ∃ p, IsONBasis (gramAt D V τ) (r.s τ) (r.B τ) p
def Rig.IsStd {V : HSp D} (r : Rig V) : Prop :=
  V.gram = 1 ∧ (∀ y, y ∈ r.Λ ↔ ∀ i, ∃ b : 𝓞 D.host.E, (b : D.host.E) = y i) ∧ ∀ τ, r.s τ = 1 ∧ r.B τ = 1
set_option genInjectivity false in
set_option genSizeOfSpec false in

structure Tri (T : Type) (A A' WW : HSp D) where

  rA : Rig A

  rA' : Rig A'

  rW : Rig WW

  ω : T → WRep A WW

  ω' : T → WRep A' WW

  vac : WO A WW → ℂ

  vac' : WO A' WW → ℂ

  e : T → AE D

  c : T → Pl D.host.E → ℕ

  f : T → WO A WW → ℂ

  f' : T → WO A' WW → ℂ

  m : Measure (GA D A)

  fd : Set (GA D A)

  m' : Measure (GA D A')

  fd' : Set (GA D A')
namespace Tri
variable {T : Type} {A A' WW : HSp D} (X : Tri T A A' WW) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D)
def ideal (S : T → Finset (Pl D.host.E)) (t : T) : Ideal (𝓞 D.host.E) := ∏ w ∈ S t, w.asIdeal ^ X.c t w
structure Is (α β : T → ((AE D)ˣ →* Circle)) (νH : T → Formalism.L2.Host.HChar D.host.E) (S : T → Finset (Pl D.host.E)) : Prop where

  rank : A.rank + A'.rank = WW.rank

  rigA : X.rA.Is

  rigA' : X.rA'.Is

  rigW : X.rW.Is

  weil : ∀ t, IsWeil ψ true A WW (β t) (β t / α t) (X.ω t)

  weil' : ∀ t, IsWeil ψ false A' WW (α t) (α t / β t) (X.ω' t)

  isVac : IsVacO ψ θ (neg A) WW (fun τ => -X.rA.s τ) X.rW.s X.rA.Λ X.rW.Λ X.vac

  isVac' : IsVacO ψ θ A' WW X.rA'.s X.rW.s X.rA'.Λ X.rW.Λ X.vac'

  idem : ∀ t, IsIdemSum (X.e t) (S t)

  expo : ∀ t, ∀ w ∈ S t, GlobalTheory.CMVal.ExpAt (νH t) w (X.c t w)

  fst : ∀ t, IsThetaAt ψ (symplO (neg A) WW) (heisO ψ (neg A) WW) (X.e t) (latO (neg A) WW X.rA.Λ X.rW.Λ fun _ => True) 1 X.vac
    (stdFst (α t / β t) (X.e t) (X.ideal S t) A WW X.rA.β X.rW.β) (X.f t)

  snd : ∀ t, IsThetaAt ψ (symplO A' WW) (heisO ψ A' WW) (cA D (X.e t)) (latO A' WW X.rA'.Λ X.rW.Λ fun _ => True) 1 X.vac'
    (stdSnd (α t / β t) (X.e t) (X.ideal S t) A.rank A' WW X.rA'.β X.rW.β) (X.f' t)

  meas : X.m.IsHaarMeasure ∧ IsFundamentalDomain (GQ A) X.fd X.m

  meas' : X.m'.IsHaarMeasure ∧ IsFundamentalDomain (GQ A') X.fd' X.m'
def ker (t : T) (P : PolF D WW.rank A.rank) (h : GA D WW) (g : GA D A) : ℂ :=
  thetaKO (X.ω t) g h (pureTensorO ψ θ (neg A) WW (fun τ => -X.rA.s τ) X.rW.s X.rA.B X.rW.B (X.f t) P)
def ker' (t : T) (P : PolF D WW.rank A'.rank) (h : GA D WW) (g : GA D A') : ℂ :=
  thetaKO (X.ω' t) g h (pureTensorO ψ θ A' WW X.rA'.s X.rW.s X.rA'.B X.rW.B (X.f' t) P)
def I (t : T) (P : PolF D WW.rank A.rank) (h : GA D WW) : ℂ := ∫ g in X.fd, X.ker ψ θ t P h g ∂X.m
def I' (t : T) (P : PolF D WW.rank A'.rank) (h : GA D WW) : ℂ := ∫ g in X.fd', X.ker' ψ θ t P h g ∂X.m'
def IsConst (c : T → ℂ) : Prop :=
  (∃ t, c t ≠ 0) ∧ ∃ (P : PolF D WW.rank A.rank) (P' : PolF D WW.rank A'.rank), ∀ t,
    (∀ h, IntegrableOn (X.ker ψ θ t P h) X.fd X.m ∧ IntegrableOn (X.ker' ψ θ t P' h) X.fd' X.m') ∧
    (∃ h, X.I' ψ θ t P' h ≠ 0) ∧ ∀ h, X.I ψ θ t P h = c t * X.I' ψ θ t P' h
def RationalSums {L : Type} [Field L] (σ : L →+* ℂ) : Prop :=
  ∃ Ω Ω' : ℂ, Ω ≠ 0 ∧ Ω' ≠ 0 ∧ ∀ t, ∀ h ∈ GfC WW,
    (∀ k, IntegrableOn (X.ker ψ θ t (MvPolynomial.monomial k 1) h) X.fd X.m ∧
      ∃ z : L, X.I ψ θ t (MvPolynomial.monomial k 1) h = Ω * σ z) ∧
    ∀ k, IntegrableOn (X.ker' ψ θ t (MvPolynomial.monomial k 1) h) X.fd' X.m' ∧
      ∃ z : L, X.I' ψ θ t (MvPolynomial.monomial k 1) h = Ω' * σ z
end Tri
variable {G₀ : Type} [Group G₀] [Fintype G₀] {Pl0 T : Type} {Fam : FamIn D.what₂.LL G₀ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D Fam Ks} (G : GridPre R)
def alpha (R : RealDat D Fam Ks) (i j : Fin D.R.m) (t : T) : (AE D)ˣ →* Circle :=
  R.toLevCh.mu t (j.1 + 1) * R.eta ^ (rkV D i j % 2)
def beta (i j : Fin D.R.m) (_ : T) : (AE D)ˣ →* Circle := G.chi (D.R.m - i) * R.eta ^ (rkV D i j % 2)
def nuH (i j : Fin D.R.m) (t : T) : Formalism.L2.Host.HChar D.host.E := R.C.mu0 j * R.xiH t / G.chiH (D.R.m - i)
open Classical in

def places (t : T) : Finset (Pl D.host.E) := G.toPlaceDat.W R.Pg ∪ R.Q t
def IsSum (N₁ N₂ : Node D) (WW : HSp D) (Λ : Submodule (𝓞 D.host.E) (Fin WW.rank → D.host.E)) : Prop :=
  N₁.V.rank + N₂.V.rank = WW.rank ∧
    ∃ (ι₁ : N₁.V.V →ₗ[D.host.E] WW.V) (ι₂ : N₂.V.V →ₗ[D.host.E] WW.V),
      Formalism.BasicNotions.HSpace.IsIsomEmb N₁.V WW ι₁ ∧ Formalism.BasicNotions.HSpace.IsIsomEmb N₂.V WW ι₂ ∧ (∀ x y, WW.hD (ι₁ x) (ι₂ y) = 0) ∧
      ∀ z : WW.V, WW.frame.equivFun z ∈ Λ ↔ ∃ x y, N₁.InLat x ∧ N₂.InLat y ∧ z = ι₁ x + ι₂ y
structure Square (i j : Fin D.R.m) where

  WW : HSp D

  X : Tri T (G.V (i + 1) (j + 1)).V (G.V i j).V WW
def Square.Is {G : GridPre R} {i j : Fin D.R.m} (Q : Square G i j) : Prop :=
  IsSum (G.V i (j + 1)) (G.V (i + 1) j) Q.WW Q.X.rW.Λ ∧ Q.X.rA.Λ = (G.V (i + 1) (j + 1)).Λ ∧ Q.X.rA'.Λ = (G.V i j).Λ ∧
    Q.X.Is R.ψ R.θ (alpha R i j) (beta G i j) (nuH G i j) (places G)
def Square.IsConst {G : GridPre R} {i j : Fin D.R.m} (Q : Square G i j) (c : T → ℂ) : Prop := Q.X.IsConst R.ψ R.θ c
def BottomInField (i j : Fin D.R.m) : Prop :=
  ∃ (A A' WW : HSp D) (X : Tri T A A' WW),
    A.rank + 2 * ((D.R.m - (j + 1)) / 2) = rkV D (i + 1) (j + 1) ∧ A'.rank + 2 * ((D.R.m - j) / 2) = rkV D i j ∧
    X.rA.IsStd ∧ X.rA'.IsStd ∧ X.rW.IsStd ∧ X.Is R.ψ R.θ (alpha R i j) (beta G i j) (nuH G i j) (places G) ∧
    X.RationalSums R.ψ R.θ D.what₂.embLL
def LRatiosInField (i j : Fin D.R.m) : Prop :=
  ∀ (t : T) (L L₀ : ℂ → ℂ), GlobalTheory.CMVal.IsHeckeL (nuH G i j t) L → GlobalTheory.CMVal.IsHeckeL (nuH G i j Fam.μ0) L₀ →
    ∀ s : ℕ, 1 ≤ s → s ≤ bigN D + 1 → ∃ ρ : D.what₂.LL, L s = D.what₂.embLL ρ * L₀ s
structure FieldCond : Prop where

  base : Formalism.L2.Host.ValLL D R.C

  aux : G.ValuesInField

  twist : ∀ t, (R.xiH t).ValuesIn 0 D.what₂.embLL

  ratios : ∀ i j, LRatiosInField G i j

  bottom : ∀ i j, BottomInField G i j
def PrimeToPolarisation : Prop :=
  ∀ t, ∀ w ∈ places G t, ((Ideal.absNorm D.host.ccK : ℕ) : 𝓞 D.host.E) ∉ w.asIdeal
def cTotal {m : ℕ} (c : Fin m → Fin m → T → ℂ) (t : T) : ℂ := ∏ i, ∏ j, c i j t
def ratio (R : RealDat D Fam Ks) (x : (AE D)ˣ) (c : Fin D.R.m → Fin D.R.m → T → ℂ) (t : T) : ℂ :=
  (R.xi t x : ℂ) * cTotal c t / cTotal c Fam.μ0
structure Concl : Prop where

  data : ∀ i j, ∃ Q : Square G i j, Q.Is

  const : ∀ i j (Q : Square G i j), Q.Is → ∃ c, Q.IsConst c

  square : ∀ i j (Q : Square G i j), Q.Is → ∀ c, Q.IsConst c → ∀ t,
    c t ≠ 0 ∧ ∃ y : D.what₂.LLˣ, D.what₂.embLL y = c t / c Fam.μ0

  total : ∀ (Q : ∀ i j, Square G i j) (c : Fin D.R.m → Fin D.R.m → T → ℂ), (∀ i j, (Q i j).Is ∧ (Q i j).IsConst (c i j)) →
    ∀ (x : (AE D)ˣ) (t : T), cTotal c t ≠ 0 ∧ ∃ y : D.what₂.LLˣ, D.what₂.embLL y = ratio R x c t
def RatiosInField : Prop :=
  ∀ (D : D7) (G₀ : Type) [Group G₀] [Fintype G₀] (Pl0 T : Type) (Fam : FamIn D.what₂.LL G₀ Pl0 T D.R.m)
    (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D Fam Ks) (F : Face D Fam) (G : GridPre R),
    R.Char F → G.Is → PrimeToPolarisation G → FieldCond G → Concl G
example : rightBlock 1 (!![3, 5] : Matrix (Fin 1) (Fin 2) ℤ) = !![5] := by decide
example (i j : ℕ) : rkV D (i + 1) (j + 1) + rkV D i j = rkV D i (j + 1) + rkV D (i + 1) j := by
  simp only [rkV]; ring
example (i j : Fin D.R.m) (t : T) : alpha R i j t / beta G i j t = R.toLevCh.mu t (j.1 + 1) / G.chi (D.R.m - i) := by
  unfold alpha beta; exact mul_div_mul_right_eq_div _ _ _
example {u v c c' : ℂ} (hv : v ≠ 0) (h : u = c * v) (h' : u = c' * v) : c = c' := mul_right_cancel₀ hv (h.symm.trans h')
end GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle
end


