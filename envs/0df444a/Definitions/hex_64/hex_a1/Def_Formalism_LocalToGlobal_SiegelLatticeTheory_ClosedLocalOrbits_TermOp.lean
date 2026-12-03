-- Prove2me | Definitions.hex_64.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOp
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOp
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T07:06:28.90826+00:00
-- url     : https://prove2.me/theorems/64a17982-b22f-55ea-8e67-45d3a1529b3e
-- title:
--   Term Op
-- statement:
--   Definitions and structural lemmas for Term Op, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/TermOp.lean

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_6f.hex_90.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_FourParts
import Definitions.hex_69.hex_cb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Corank
import Definitions.hex_ee.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GGMirabolic
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_24.hex_41.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PackageTie
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open scoped Classical ComplexConjugate TensorProduct
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix
namespace Formalism.L2.SG.TermOp
section Gen
variable {V V' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℂ V']
def rk1 (v : V) (w : V') : V' →L[ℂ] V := (innerSL ℂ w).smulRight v
variable {G : Type*} [Group G] [MeasurableSpace G]
def OO [CompleteSpace V] (μ : Measure G) (Ω : Set G) (Ph : G → V) (Ph' : G → V') (γ : G) :
    V' →L[ℂ] V :=
  ∫ x in Ω, rk1 (Ph x) (Ph' (γ⁻¹ * x)) ∂μ
def OOInt (μ : Measure G) (Ω : Set G) (Ph : G → V) (Ph' : G → V') (γ : G) : Prop :=
  IntegrableOn (fun x => rk1 (Ph x) (Ph' (γ⁻¹ * x))) Ω μ
end Gen
section Flag
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
def mapFlag (γ : S.V ≃ₗ[E] S.V) (hγ : γ ∈ Formalism.HermitianLatticesTheory.isom S.hT) (F : FlagG S r T) : FlagG S r T where
  e := fun a => γ (F.e a)
  z := γ F.z
  e_indep := F.e_indep.map' (γ : S.V →ₗ[E] S.V) (LinearEquiv.ker γ)
  e_iso a b := by rw [hγ]; exact F.e_iso a b
  z_orth a := by rw [hγ]; exact F.z_orth a
  z_norm := by rw [hγ]; exact F.z_norm
def mapLF (γ : S.V ≃ₗ[E] S.V) (F : LFlag S r T) : LFlag S r T :=
  if h : γ ∈ Formalism.HermitianLatticesTheory.isom S.hT then ⟨mapFlag γ h F.fl, γ F.zt⟩ else F
end Flag
section GT
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
def RatLink (x : X.B.I.GA) (γ : (VS D).V ≃ₗ[D.host.E] (VS D).V) : Prop :=
  ∃ M : GL (Fin X.B.I.n) X.B.I.E, M ∈ Formalism.UG.UJ (starRingEnd X.B.I.E) X.B.I.J ∧
    (∀ v, uMat (x.1 v) =
      (X.B.I.P v)⁻¹ * (M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E).map (X.B.I.φ v) * X.B.I.P v) ∧
    X.B.I.fmat x.2 =
      (M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E).map (Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F)) ∧
    ∀ y, X.crd (γ y) = (M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) *ᵥ X.crd y
variable (u u' : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
  (F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E))
def GCar (Λ Λ' : Submodule (𝓞 D.host.E) (VS D).V) : Type :=
  {p : X.B.I.GA × ((VS D).V ≃ₗ[D.host.E] (VS D).V) //
    RatLink X p.1 p.2 ∧ p.2 ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT ∧ Formalism.HermitianLatticesTheory.gmap p.2 Λ' = Λ ∧
      TermDef.PD D Λ (lf D F0) u' (mapLF p.2 (lf D F0'))}
def GRel (Λ Λ' : Submodule (𝓞 D.host.E) (VS D).V) (p q : GCar X u u' F0 F0' Λ Λ') : Prop :=
  ∃ n ∈ NLam Λ (lf D F0), ∃ n' ∈ NLam Λ' (lf D F0'), q.1.2 = n * p.1.2 * n'
def GQ (Λ Λ' : Submodule (𝓞 D.host.E) (VS D).V) : Type := Quot (GRel X u u' F0 F0' Λ Λ')
structure GTerm (what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)) where
  lam : Submodule (𝓞 D.host.E) (VS D).V
  mem : lam ∈ what₂
  lam' : Submodule (𝓞 D.host.E) (VS D).V
  mem' : lam' ∈ rows'
  cls : GQ X u u' F0 F0' lam lam'
variable {X u u' F0 F0'} {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
def GTerm.rep (t : GTerm X u u' F0 F0' what₂ rows') : GCar X u u' F0 F0' t.lam t.lam' := Quot.out t.cls
def GTerm.pt (t : GTerm X u u' F0 F0' what₂ rows') : X.B.I.GA := t.rep.1.1
def GTerm.lin (t : GTerm X u u' F0 F0' what₂ rows') : (VS D).V ≃ₗ[D.host.E] (VS D).V := t.rep.1.2
def GTerm.frame (t : GTerm X u u' F0 F0' what₂ rows') : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E) :=
  mapLF t.lin (lf D F0')
def GTerm.toTerm (t : GTerm X u u' F0 F0' what₂ rows') : TermDef.Term D u u' F0 what₂ :=
  ⟨t.lam, t.mem, TermDef.mk _ _ _ ⟨t.frame, t.rep.2.2.2.2⟩⟩
def GTerm.G (t : GTerm X u u' F0 F0' what₂ rows') : D.host.E := t.toTerm.G
def GTerm.relevant (t : GTerm X u u' F0 F0' what₂ rows') : Prop := t.toTerm.relevant
def GTerm.generic (t : GTerm X u u' F0 F0' what₂ rows') : Prop := t.toTerm.generic
def GTerm.isId (t : GTerm X u u' F0 F0' what₂ rows') : Prop := Formalism.L2.SG.FourParts.termIsId t.toTerm
variable (X u u' F0 F0')
def FrameTie : Prop :=
  (∀ a, F0.e a = X.eX a) ∧ F0.z = X.zu u ∧ (∀ a, F0'.e a = X.eX a) ∧ F0'.z = X.zu u'
def ToTermRel : Prop :=
  ∀ (Λ Λ' : Submodule (𝓞 D.host.E) (VS D).V) (p q : GCar X u u' F0 F0' Λ Λ'), GRel X u u' F0 F0' Λ Λ' p q →
    TermDef.Rel Λ (lf D F0) (TermDef.PD D Λ (lf D F0) u')
      ⟨mapLF p.1.2 (lf D F0'), p.2.2.2.2⟩ ⟨mapLF q.1.2 (lf D F0'), q.2.2.2.2⟩
def LiftOnto (what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)) : Prop :=
  ∀ t : TermDef.Term D u u' F0 what₂, ∃ s : GTerm X u u' F0 F0' what₂ rows', s.toTerm = t
end GT
section Real
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word}
  {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)} {F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)}
  {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
variable (X F0 F0') in

def ROset (Λ Λ' : Submodule (𝓞 D.host.E) (VS D).V) (γ : (VS D).V ≃ₗ[D.host.E] (VS D).V) : Set X.B.I.Ginf :=
  {y | ∃ (x : X.B.I.GA) (n : (VS D).V ≃ₗ[D.host.E] (VS D).V), RatLink X x n ∧ y = x.1 ∧
    n ∈ NLam Λ (lf D F0) ∧ γ⁻¹ * n * γ ∈ NLam Λ' (lf D F0')}
def ROinf (t : GTerm X u u' F0 F0' what₂ rows') : Set X.B.I.Ginf := ROset X F0 F0' t.lam t.lam' t.lin
def FundOf (t : GTerm X u u' F0 F0' what₂ rows') : Set X.B.I.Ginf :=
  if h : ∃ Ω, Formalism.L2.SG.HidaSetting.IsSFund X.B.I (ROinf t) Ω then h.choose else ∅
def OOt (t : GTerm X u u' F0 F0' what₂ rows') : X.Vpi u' →L[ℂ] X.Vpi u :=
  haveI := FiniteDimensional.complete ℂ (X.Vpi u)
  OO (Formalism.L2.SG.ProjRows.muInf X.B.I) (FundOf t) (X.Wu u) (X.Wu u') t.pt.1
variable (X u u' F0 F0' what₂ rows')
def FundExists : Prop :=
  ∀ t : GTerm X u u' F0 F0' what₂ rows', ∃ Ω, Formalism.L2.SG.HidaSetting.IsSFund X.B.I (ROinf t) Ω
def OOIntAll : Prop :=
  ∀ t : GTerm X u u' F0 F0' what₂ rows',
    OOInt (Formalism.L2.SG.ProjRows.muInf X.B.I) (FundOf t) (X.Wu u) (X.Wu u') t.pt.1
def OOFundIndep : Prop :=
  ∀ (t : GTerm X u u' F0 F0' what₂ rows') (Ω : Set X.B.I.Ginf),
    Formalism.L2.SG.HidaSetting.IsSFund X.B.I (ROinf t) Ω →
      (haveI := FiniteDimensional.complete ℂ (X.Vpi u)
       OO (Formalism.L2.SG.ProjRows.muInf X.B.I) Ω (X.Wu u) (X.Wu u') t.pt.1) = OOt t
end Real
section Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
open Formalism.L2.SG.HidaSetting in

def chiN (κ : X.B.I.Gf) : ℂ :=
  X.psiEf (divN X.B.I X.B.g (∑ a, hA X.B.I (X.f0 a) (X.B.I.fmat κ *ᵥ nxt X.e0 X.z0 a)))
open Formalism.L2.SG.HidaSetting in

def chiL (κ : X.B.I.Gf) : ℂ :=
  X.psiEf (divN X.B.I X.B.g (∑ i : Fin D.R.k,
    if h : i.1 + 1 < D.R.k then hA X.B.I (X.bwd i) (X.B.I.fmat κ *ᵥ X.bw ⟨i.1 + 1, h⟩) else 0))
variable (u u' : D.what₂.Word)
def kOf (a b : X.B.I.Gf) (x : X.B.I.GA) : X.B.I.Gf := (a * X.xu u)⁻¹ * x.2 * (b * X.xu u')
end Fin
section Cols
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.PoincareInHH.PoincareSetting
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u : D.what₂.Word)
  (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V))
structure ColSys where
  Cl : Type
  [fin : Fintype Cl]
  lamOf : Cl → Submodule (𝓞 D.host.E) (VS D).V
  lam_mem : ∀ ρ, lamOf ρ ∈ what₂
  h : Cl → Hfin X u
  base : Submodule (𝓞 D.host.E) (VS D).V → Cl
  base_lam : ∀ Λ ∈ what₂, lamOf (base Λ) = Λ
  lat_eq : ∀ ρ (y : (VS D).V), y ∈ lamOf ρ ↔
    X.B.I.fmat ((h ρ : X.B.I.Gf) * X.xu u)⁻¹ *ᵥ Formalism.L2.SG.HidaSetting.incl X.B.I (X.crd y) ∈ X.B.I.Lf
attribute [instance] ColSys.fin
variable {X u what₂}
def ColReps (hK : X.LevelSubgroupCharacter) (cs : ColSys X u what₂) : Prop :=
  ∀ h : Hfin X u, ∃! ρ : cs.Cl, ∃ (γ : Gam X u) (κ : Ku X u hK), h = iotaF X u γ * cs.h ρ * (κ : Hfin X u)
abbrev CM (cs : ColSys X u what₂) : Type := PiLp 2 (fun _ : cs.Cl => X.Vpi u)
def sharp (hK : X.LevelSubgroupCharacter) (cs : ColSys X u what₂) (T : Cu X u hK) : CM cs :=
  WithLp.toLp 2 fun ρ => (InnerProductSpace.toDual ℂ (X.Vpi u)).symm
    (LinearMap.toContinuousLinearMap ((LinearMap.proj ((1 : Hinf X u), cs.h ρ)).comp T.1))
end Cols
section Op
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.PoincareInHH.PoincareSetting
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word}
  {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)} {F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)}
  {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
  (cs : ColSys X u what₂) (cs' : ColSys X u' rows') (FdN FdN' : Set X.B.I.Ginf)
def scl : ℝ := (Real.sqrt (c0X X u FdN * c0X X u' FdN'))⁻¹
def blk (t : GTerm X u u' F0 F0' what₂ rows') (ρ : cs.Cl) (ρ' : cs'.Cl) : X.Vpi u' →L[ℂ] X.Vpi u :=
  if cs.lamOf ρ = t.lam ∧ cs'.lamOf ρ' = t.lam' ∧
      kOf X u u' (cs.h ρ : X.B.I.Gf) (cs'.h ρ' : X.B.I.Gf) t.pt ∈ X.K2 then
    ((scl FdN FdN' (X := X) (u := u) (u' := u') * X.volK2 : ℝ) : ℂ) •
      (X.chi2 (kOf X u u' (cs.h ρ : X.B.I.Gf) (cs'.h ρ' : X.B.I.Gf) t.pt) • OOt t)
  else 0
def aTermL (t : GTerm X u u' F0 F0' what₂ rows') : CM cs' →ₗ[ℂ] CM cs where
  toFun φ := WithLp.toLp 2 fun ρ => ∑ ρ', blk cs cs' FdN FdN' t ρ ρ' (φ ρ')
  map_add' φ ψ := by
    ext ρ
    simp [Finset.sum_add_distrib]
  map_smul' c φ := by
    ext ρ
    simp [Finset.smul_sum]
def aTerm (t : GTerm X u u' F0 F0' what₂ rows') : CM cs' →L[ℂ] CM cs :=
  LinearMap.toContinuousLinearMap (aTermL cs cs' FdN FdN' t)
def op (t : GTerm X u u' F0 F0' what₂ rows') : Formalism.L2.SG.PackageTie.HS (CM cs') (CM cs) :=
  Formalism.L2.SG.PackageTie.hsEmb (aTerm cs cs' FdN FdN' t)
end Op
section Typed
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
structure TypedRed where
  Pl : Type
  [fPl : Fintype Pl]
  Fq : Pl → Type
  [fld : ∀ v, Field (Fq v)]
  [fin : ∀ v, Fintype (Fq v)]
  res : ∀ v, ↥(IntAf X.B.I.F X.B.I.E) →+* Fq v
  res_surj : ∀ v, Function.Surjective (res v)
  res_joint : Function.Surjective (fun (x : ↥(IntAf X.B.I.F X.B.I.E)) (v : Pl) => res v x)
  res_ker : ∀ x : ↥(IntAf X.B.I.F X.B.I.E),
    (∀ v, res v x = 0) ↔ Formalism.L2.SG.HidaSetting.ZMod' X.B.I X.B.g (X.ew * x)
  res_ew : ∀ v (x : ↥(IntAf X.B.I.F X.B.I.E)),
    res v ⟨X.ew * x, (IntAf X.B.I.F X.B.I.E).mul_mem X.ew_int x.2⟩ = res v x
  card_q : ∀ v, Fintype.card (Fq v) = D.host.g 0 ∨ Fintype.card (Fq v) = D.host.g 1
  psi0 : ∀ v, AddChar (Fq v) ℂ
  psi_eq : ∀ x : ↥(IntAf X.B.I.F X.B.I.E), (x : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) = X.ew * x →
    ∏ v, psi0 v (res v x) = X.psiEf (Formalism.L2.SG.HidaSetting.divN X.B.I X.B.g x)
attribute [instance] TypedRed.fPl TypedRed.fld TypedRed.fin
variable {X} (TR : TypedRed X)
def resT (v : TR.Pl) (x : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) : TR.Fq v :=
  if h : x ∈ IntAf X.B.I.F X.B.I.E then TR.res v ⟨x, h⟩ else 0
def leviM (κ : X.B.I.Gf) (v : TR.Pl) : Matrix (Fin D.R.k) (Fin D.R.k) (TR.Fq v) :=
  fun i j => resT TR v (Formalism.L2.SG.HidaSetting.hA X.B.I (X.bwd i) (X.B.I.fmat κ *ᵥ X.bw j))
def levi (κ : X.B.I.Gf) : ∀ v : TR.Pl, GL (Fin D.R.k) (TR.Fq v) := fun v =>
  if h : IsUnit (leviM TR κ v).det then Matrix.nonsingInvUnit (leviM TR κ v) h else 1
abbrev Iof : Type := ∀ v : TR.Pl, GL (Fin D.R.k) (TR.Fq v)
end Typed
section Split
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.PoincareInHH.PoincareSetting
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word}
  {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)} {F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)}
  {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
  (TR : TypedRed X) (cs : ColSys X u what₂) (cs' : ColSys X u' rows') (FdN FdN' : Set X.B.I.Ginf)
def iotaOf (t : GTerm X u u' F0 F0' what₂ rows') : Iof TR :=
  levi TR (kOf X u u' (cs.h (cs.base t.lam) : X.B.I.Gf) (cs'.h (cs'.base t.lam') : X.B.I.Gf) t.pt)
variable (what₂ rows') in

abbrev Rw : Type := {Λ // Λ ∈ what₂} × {Λ' // Λ' ∈ rows'} × Iof TR
def rowOf (t : GTerm X u u' F0 F0' what₂ rows') : Rw what₂ rows' TR :=
  (⟨t.lam, t.mem⟩, ⟨t.lam', t.mem'⟩, iotaOf TR cs cs' t)
variable (X u u' what₂ rows') in

abbrev H1 : Type :=
  PiLp 2 (fun _ : {Λ // Λ ∈ what₂} × {Λ' // Λ' ∈ rows'} => Formalism.L2.SG.PackageTie.HS (X.Vpi u') (X.Vpi u))
def ampN (t : GTerm X u u' F0 F0' what₂ rows') : X.Vpi u' →L[ℂ] X.Vpi u :=
  ((scl FdN FdN' (X := X) (u := u) (u' := u') * X.volK2 : ℝ) : ℂ) •
    (chiN X (kOf X u u' (cs.h (cs.base t.lam) : X.B.I.Gf) (cs'.h (cs'.base t.lam') : X.B.I.Gf) t.pt) • OOt t)
def wt (t : GTerm X u u' F0 F0' what₂ rows') : ℝ := Real.sqrt (wRow D F0 t.lam * wRow D F0' t.lam')
def vec (t : GTerm X u u' F0 F0' what₂ rows') : H1 X u u' what₂ rows' :=
  WithLp.toLp 2 fun q => if q = (⟨t.lam, t.mem⟩, ⟨t.lam', t.mem'⟩) then
    ((wt t : ℝ) : ℂ) • Formalism.L2.SG.PackageTie.hsEmb (ampN cs cs' FdN FdN' t) else 0
def GG (i j : Iof TR) : ℂ := conj (Formalism.L2.SG.GGMirabolic.gamProd TR.psi0 (j⁻¹ * i))
def Gam1 : ℝ := (Formalism.L2.SG.GGMirabolic.gamProd TR.psi0 (1 : Iof TR)).re
def Gt (t : GTerm X u u' F0 F0' what₂ rows') : ℝ := if t.G = 0 then 0 else 1
def s0T (t₁ t₂ : GTerm X u u' F0 F0' what₂ rows') : ℕ :=
  if t₁.lam = t₂.lam ∧ t₁.lam' = t₂.lam' then
    Lat.s0 t₁.lam (lf D F0) t₁.frame t₂.frame (t₂.lin * t₁.lin⁻¹) D.R.k else 0
def scalT (t₁ t₂ : GTerm X u u' F0 F0' what₂ rows') : Prop :=
  (t₁.lam = t₂.lam ∧ t₁.lam' = t₂.lam') ∧
    Lat.s0 t₁.lam (lf D F0) t₁.frame t₂.frame (t₂.lin * t₁.lin⁻¹) D.R.k = 1 ∧
    IsScalar t₁.lam (lf D F0) t₁.frame t₂.frame (t₂.lin * t₁.lin⁻¹)
variable (F0 F0') in

def tOf : Formalism.FourierDecayAlt.PB.Terms (GTerm X u u' F0 F0' what₂ rows') (Rw what₂ rows' TR) (Iof TR)
    (Formalism.L2.SG.PackageTie.HS (CM cs') (CM cs)) (H1 X u u' what₂ rows') where
  op := op cs cs' FdN FdN'
  vec := vec cs cs' FdN FdN'
  rowOf := rowOf TR cs cs'
  io := fun r => r.2.2
  isId := GTerm.isId
  G := Gt
  gener := GTerm.generic
  GG := GG TR
  Gam1 := Gam1 TR
  s0 := s0T
  scal := scalT
end Split
end Formalism.L2.SG.TermOp


