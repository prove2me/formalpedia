-- Prove2me | Definitions.hex_2f.hex_ef.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LiftFormsMainTerm
-- name    : Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LiftFormsMainTerm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T11:38:13.00779+00:00
-- url     : https://prove2.me/theorems/2fef9fea-c8d8-5e9b-bb13-eef687ea5fe3
-- title:
--   Lift Forms Main Term
-- statement:
--   Definitions and structural lemmas for Lift Forms Main Term, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/LiftFormsMainTerm.lean

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_40.hex_92.Def_Formalism_LocalRingCardinality_KernelPlaceMeanBound
import Definitions.hex_ab.hex_13.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasSign
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_ea.hex_a7.Thm_Formalism_L2_Host_HostTied_embE
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
namespace GlobalTheory.IndefiniteRowSideFullHecke.LiftFormsMainTerm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (D) in

structure Sizes (b : ℝ) : Prop where
  e_pos : ∀ τ j, 0 < (D.hc τ).e j
  e_le : ∀ τ j, (((D.hc τ).e j : ℚ) : ℝ) ≤ 2 * b
  v_nonneg : ∀ τ i, 0 ≤ (D.hc τ).v i
  v_le : ∀ τ i, (((D.hc τ).v i : ℚ) : ℝ) ≤ b
  be_le : ∀ τ i j, |(((D.hc τ).b i - (D.hc τ).e j : ℚ) : ℝ)| ≤ b
  g_ge : ∀ i, ((D.R.k : ℝ) * b) ^ 8 ≤ (D.host.g i : ℝ)
variable (D) in

def Lpr (b : ℝ) : ℝ := Real.log (b * D.host.rdE * ((D.host.g 0 : ℝ) * D.host.g 1) * D.R.nV)
abbrev pW (i : Fin D.R.m) (ρ : D.what₂.Tau) : ℕ := ((Wc D i).sig (tauE D ρ)).1
abbrev qW (i : Fin D.R.m) (ρ : D.what₂.Tau) : ℕ := ((Wc D i).sig (tauE D ρ)).2
def apAt (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ) (ρ : D.what₂.Tau) : ℕ → ℕ := aPl D i (pW i ρ) (lab σ ρ)
def amAt (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ) (ρ : D.what₂.Tau) : ℕ → ℕ := aMi D i (pW i ρ) (qW i ρ) (lab σ ρ)
def mainTerm (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ) : ℝ :=
  ∑ ρ : D.what₂.Tau, (Formalism.BasicNotions.DV.logHook (pW i ρ) (fun n => (apAt i σ ρ n : ℝ)) +
    Formalism.BasicNotions.DV.logHook (qW i ρ) (fun n => (amAt i σ ρ n : ℝ)))
def deltaAtEmb (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ) : PolF D (Wc D i).rank (Vc D i).rank :=
  delta (pW i) (qW i) (apAt i σ) (amAt i σ)
def SameOnK (σ : D.what₂.LL →+* ℂ) : Prop :=
  ∀ a : D.host.E, a ∈ D.host.K → σ (D.embE a) = D.what₂.embLL (D.embE a)
def absPow (half : Bool) (P : Pl D.host.E) (k : D.host.E) : ℂ :=
  cond half ((Real.sqrt (NumberField.FinitePlace.mk P k) : ℝ) : ℂ) 1
def IsConjChr (s : ℂ →+* ℂ) (half : Bool) (c c' : (AE D)ˣ →* Circle) : Prop :=
  IsHeckeChar D c' ∧ ∀ (P : Pl D.host.E) (e : AE D), Formalism.L2.JoinChr.IsPlIdem D e P →
    ∀ (k : D.host.Eˣ) (x : (AE D)ˣ), (x : AE D) = Formalism.L2.JoinChr.locE D e (k : D.host.E) →
      ((c' x : Circle) : ℂ) * absPow half P k = s (((c x : Circle) : ℂ) * absPow half P k)
def conjRes (s : ℂ →+* ℂ) (χ : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ) : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ :=
  fun PP => (Units.map s.toMonoidHom).comp (χ PP)
open Classical in

def omegaP {a b : ℕ} {Pg : Finset (Pl D.host.E)} {r : ℕ} (P : LevelP Pg r ℂ) (χ : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ)
    (y : ∀ PP : Pl D.host.E, Matrix (Fin b) (Fin a) (kP PP)) : ℂ :=
  if h : (∀ PP ∈ Pg, LowZero r (y PP)) ∧
      ∃ g : P.H, ∀ PP : Pg, ((g.1 PP : GL (Fin r) (kP PP.1)) : Matrix (Fin r) (Fin r) (kP PP.1)) = topL r (y PP.1) then
    ((P.chi h.2.choose : ℂˣ) : ℂ) *
      ∏ PP : Pg, ((χ PP.1 (Matrix.GeneralLinearGroup.det (h.2.choose.1 PP)) : ℂˣ) : ℂ)
  else 0
open Classical in

def IsLevelVec (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D)
    (sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ)
    (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E))
    (βS : GL (Fin S.rank) (Datum.EAf D)) (βT : GL (Fin T.rank) (Datum.EAf D))
    {Pg : Finset (Pl D.host.E)} {r : ℕ} (P : LevelP Pg r ℂ) (χ : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ)
    (Q : Finset (Pl D.host.E)) (ξ : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ) (f₀ f : WO S T → ℂ) : Prop :=
  IsVacO ψ θ S T (fun _ => 1) sT ΛS ΛT f₀ ∧ ∃ e : AE D, IsIdemSum e (Pg ∪ Q) ∧
    IsThetaAt ψ (symplO S T) (heisO ψ S T) (cA D e) (latO S T ΛS ΛT fun _ => True) 1 f₀
      (fun x => if IsHalf (cA D e) x ∧ IsIntM (frMapAdj S T βS βT x) then
        omegaP P χ (fun PP => redM PP (frMapAdj S T βS βT x)) *
          omegaQ Q T.rank ξ (-1) (fun PP => redM PP (frMapAdj S T βS βT x))
        else 0) f
def defForms {V : HSp D} (c : CoefA V) (β : GL (Fin V.rank) (Lev.EAf D)) (L : LevDat D.host.E ℂ V.rank) :
    Submodule ℂ (GA D V → c.W) where
  carrier := {f | (∀ γ ∈ GQ V, ∀ h, f (γ * h) = f h) ∧ (∀ u ∈ GinfC V, ∀ h, f (h * u) = c.ρ u⁻¹ (f h)) ∧
    ∀ κ ∈ levG V β L, ∀ h, f (h * κ) = levChi V β L κ • f h}
  add_mem' := by
    rintro f g ⟨f1, f2, f3⟩ ⟨g1, g2, g3⟩
    refine ⟨fun γ hγ h => ?_, fun u hu h => ?_, fun κ hκ h => ?_⟩
    · simp only [Pi.add_apply, f1 γ hγ, g1 γ hγ]
    · simp only [Pi.add_apply, f2 u hu, g2 u hu, map_add]
    · simp only [Pi.add_apply, f3 κ hκ, g3 κ hκ, smul_add]
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ => by simp, fun _ _ _ => by simp⟩
  smul_mem' := by
    rintro a f ⟨f1, f2, f3⟩
    refine ⟨fun γ hγ h => ?_, fun u hu h => ?_, fun κ hκ h => ?_⟩
    · simp only [Pi.smul_apply, f1 γ hγ]
    · simp only [Pi.smul_apply, f2 u hu, map_smul]
    · simp only [Pi.smul_apply, f3 κ hκ, smul_comm a]
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
def GoodPlaces (R : RealDat D A Ks) (t : T) : Prop :=
  ∀ PP : Pl D.host.E, PP ∈ R.Pg ∨ PP ∈ R.Q t →
    ((D.host.QS * D.host.q * D.host.d * Ideal.absNorm D.host.ccK : ℕ) : 𝓞 D.host.E) ∉ PP.asIdeal
open Classical in

def finS (R : RealDat D A Ks) (t : T) : Finset (HeightOneSpectrum (𝓞 D.host.F)) :=
  (R.Pg ∪ R.Q t).image fun PP => PP.under (𝓞 D.host.F)
def levV (R : RealDat D A Ks) (i : Fin D.R.m) (t : T) (s : ℂ →+* ℂ) (P : LevelP R.Pg D.R.r ℂ) :
    LevDat D.host.E ℂ (Vc D i).rank where
  r := D.R.r
  hr := r_le_V i
  t := D.R.t
  s := 1
  Pg := R.Pg
  Q := R.Q t
  P := P
  cg := fun _ PP => (conjRes s (R.chi ((i : ℕ) + 1)) PP)⁻¹
  xq := conjRes s (R.xiR t)
def typeVec (R : RealDat D A Ks) (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ) (P : LevelP R.Pg D.R.r ℂ) :
    Submodule ℂ (R.HW i σ).H :=
  (Mult R.θ (R.MW i σ) (levS _ (R.βW i) (R.datWp i P)) (levChi _ (R.βW i) (R.datWp i P))).comap (R.HW i σ).e
def typePart (R : RealDat D A Ks) (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ) (t : T) (P : LevelP R.Pg D.R.r ℂ)
    (c : Pl D.host.E → List ℤ → ℂ) : Submodule ℂ (R.HW i σ).H :=
  (partFull R.θ (R.MW i σ) (levS _ (R.βW i) (R.datWp i P)) (levChi _ (R.βW i) (R.datWp i P)) (finS R t) c).comap (R.HW i σ).e
set_option genInjectivity false in
set_option genSizeOfSpec false in

structure LiftInput (R : RealDat D A Ks) (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ) where

  mu : (AE D)ˣ →* Circle

  eta : (AE D)ˣ →* Circle

  om : GA D (Vc D i) × GA D (Wc D i) →* Module.End ℂ (WO (Vc D i) (Wc D i) → ℂ)

  BV : D.what₂.Tau → Matrix (Fin (Vc D i).rank) (Fin (Vc D i).rank) ℂ

  BW : D.what₂.Tau → Matrix (Fin (Wc D i).rank) (Fin (Wc D i).rank) ℂ

  vac : WO (Vc D i) (Wc D i) → ℂ

  vec : WO (Vc D i) (Wc D i) → ℂ

  coef : CoefA (Vc D i)

  io : LowT (R.MW i σ) →ₗ[ℂ] coef.W →ₗ[ℂ] PolF D (Wc D i).rank (Vc D i).rank

  ν : Measure (GA D (Vc D i))

  fd : Set (GA D (Vc D i))
namespace LiftInput
variable {R : RealDat D A Ks} {i : Fin D.R.m} {σ : D.what₂.LL →+* ℂ} (X : LiftInput R i σ)
def pt : PolF D (Wc D i).rank (Vc D i).rank → (WO (Vc D i) (Wc D i) → ℂ) :=
  pureTensorO R.ψ R.θ (Vc D i) (Wc D i) (fun _ => 1) (cart (R.MW i σ)) X.BV X.BW X.vec
structure Is (t : T) (s : ℂ →+* ℂ) (P : LevelP R.Pg D.R.r ℂ) : Prop where
  mu : IsConjChr s false (R.toLevCh.mu t ((i : ℕ) + 1)) X.mu
  eta : IsConjChr s true R.eta X.eta
  om : IsWeilDatumO R.ψ (Vc D i) (Wc D i) X.mu (X.mu * X.eta⁻¹) X.om
  BV : ∀ τ, IsONBasis (gramAt D (Vc D i) τ) 1 (X.BV τ) (Vc D i).rank
  BW : ∀ τ, IsONBasis (gramAt D (Wc D i) τ) (cart (R.MW i σ) τ) (X.BW τ) (pW i τ)
  vec : IsLevelVec R.ψ R.θ (Vc D i) (Wc D i) (cart (R.MW i σ)) (R.ΛV i) (R.ΛW i) (R.βV i) (R.βW i) P
    (conjRes s (R.chi ((i : ℕ) + 1))) (R.Q t) (conjRes s (R.xiR t)) X.vac X.vec
  coef : X.coef.Is
  io : IsIoW R.θ (R.MW i σ) X.coef X.om X.pt (deltaAtEmb i σ) X.io
  meas : IsMeasDef (Vc D i) (lev D.sp.cm (Vc D i).gram (R.βV i) (levV R i t s P)) X.ν X.fd
abbrev src (t : T) (s : ℂ →+* ℂ) (P : LevelP R.Pg D.R.r ℂ) : Submodule ℂ (GA D (Vc D i) → X.coef.W) :=
  defForms X.coef (R.βV i) (levV R i t s P)
variable {t : T} {s : ℂ →+* ℂ} {P : LevelP R.Pg D.R.r ℂ}
def IsLift (th : X.src t s P →ₗ[ℂ] (R.HW i σ).H) : Prop :=
  ∃ thP, Lift.IsThetaP X.ν X.fd (fun g h f => thetaKO X.om h g f) X.pt X.io (X.src t s P) thP ∧
    ∀ (f : X.src t s P) (v : ∀ ρ, lowT (R.MW i σ) ρ),
      (R.HW i σ).e (th f) (fun ρ => v ρ) = thP f (PiTensorProduct.tprod ℂ v)
def IsAdjVal (th : X.src t s P →ₗ[ℂ] (R.HW i σ).H) (U : (R.HW i σ).H) (f : X.src t s P) : Prop :=
  ∀ f' : X.src t s P,
    IntegrableOn (fun h => ⟪(f' : GA D (Vc D i) → X.coef.W) h, (f : GA D (Vc D i) → X.coef.W) h⟫_ℂ) X.fd X.ν ∧
      ((Nat.card P.H : ℂ))⁻¹ * ⟪th f', U⟫_ℂ =
        ∫ h in X.fd, ⟪(f' : GA D (Vc D i) → X.coef.W) h, (f : GA D (Vc D i) → X.coef.W) h⟫_ℂ ∂X.ν
def ActsBy (th : X.src t s P →ₗ[ℂ] (R.HW i σ).H) (N : Submodule ℂ (R.HW i σ).H) (l : ℝ) : Prop :=
  ∀ U ∈ N, ∃ f : X.src t s P, X.IsAdjVal th U f ∧ th f = (l : ℂ) • U
end LiftInput
def ScalarBoundAt (R : RealDat D A Ks) (b : ℝ) (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ) (s : ℂ →+* ℂ) (t : T) : Prop :=
  ∃ lam : (Pl D.host.E → List ℤ → ℂ) → ℝ,
    ∀ (P : LevelP R.Pg D.R.r ℂ) (X : LiftInput R i σ), X.Is t s P →
      (∃ th : X.src t s P →ₗ[ℂ] (R.HW i σ).H, X.IsLift th) ∧
      ∀ th : X.src t s P →ₗ[ℂ] (R.HW i σ).H, X.IsLift th →
        (∀ f, th f ∈ typeVec R i σ P) ∧
        ∀ c, typePart R i σ t P c ≠ ⊥ →
          X.ActsBy th (typePart R i σ t P c) (lam c) ∧ 0 < lam c ∧
            mainTerm i σ - 8 * ((D.R.f : ℝ) * (D.R.nV : ℝ) ^ 2 * Lpr D b) ≤ Real.log (lam c)
def AdelicLiftScalarBound (R : RealDat D A Ks) (F : Face D A) (b : ℝ) : Prop :=
  R.Char F → Sizes D b → ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ) (s : ℂ →+* ℂ) (t : T),
    SameOnK σ → s.comp D.what₂.embLL = σ → GoodPlaces R t → ScalarBoundAt R b i σ s t
def LiftInputExists (R : RealDat D A Ks) (F : Face D A) : Prop :=
  R.Char F → ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ) (s : ℂ →+* ℂ) (t : T),
    SameOnK σ → s.comp D.what₂.embLL = σ → GoodPlaces R t → ∀ P : LevelP R.Pg D.R.r ℂ, ∃ X : LiftInput R i σ, X.Is t s P
def ofReal (R : RealDat D A Ks) (i : Fin D.R.m) (t : T) : LiftInput R i (sg0 D A) where
  mu := R.toLevCh.mu t ((i : ℕ) + 1)
  eta := R.eta
  om := R.ωP i t
  BV := R.BV i
  BW := onb (R.MW i (sg0 D A))
  vac := R.vacP i
  vec := R.vP i t
  coef := R.cV i
  io := R.ioP i
  ν := R.νV i t
  fd := R.fdV i t
end GlobalTheory.IndefiniteRowSideFullHecke.LiftFormsMainTerm
end


