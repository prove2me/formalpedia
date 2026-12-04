-- Prove2me | Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T11:54:01.135311+00:00
-- url     : https://prove2.me/theorems/60613e69-baed-5222-a952-59d3438e06b3
-- title:
--   Kernel Norm Constant Spec
-- statement:
--   Definitions and structural lemmas for Kernel Norm Constant Spec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/KernelNormConstantSpec.lean

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_f9.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BasePlaceNotMemChiGridBadPlaces
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_bb.hex_63.Thm_Formalism_L2_Theta_PhiYupTied_kernel
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_ba.hex_72.Thm_GlobalTheory_SignedHC_highestWeight_antitone
import Theorems.hex_88.hex_9e.Thm_GlobalTheory_SignedHC_highestWeight_int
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker
namespace GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : Type}
open Classical in

def wtOf (n : ℕ) (E : Finset ℚ) : DomWeight n :=
  if h : E.card = n ∧ InCoset (((n : ℚ) - 1) / 2) E then
    ⟨fun a => ⌊highestWeight E h.1 a⌋, fun _ _ hab => Int.floor_mono (highestWeight_antitone h.1 h.2 hab)⟩
  else ⟨0, antitone_const⟩
theorem wtOf_cast {n : ℕ} {E : Finset ℚ} (h : E.card = n) (hE : InCoset (((n : ℚ) - 1) / 2) E) (a : Fin n) :
    ((wtOf n E).w a : ℚ) = highestWeight E h a := by
  obtain ⟨z, hz⟩ := highestWeight_int h hE a
  simp [wtOf, dif_pos (And.intro h hE), hz]
def dualSubst (K ι : Type) [Field K] (n : ℕ) : Pol K ι n →ₐ[K] Pol K ι n :=
  aeval fun v => (Matrix.of fun a s : Fin n => (X (v.1, a, s) : Pol K ι n)).adjugate v.2.2.rev v.2.1
def IsFunForm {K ι : Type} [Field K] [Fintype ι] {n : ℕ} (σ : ι → DomWeight n) (F : VV K σ)
    (f : VV K fun τ => (σ τ).dual) : Prop :=
  f.1 * ∏ τ, frDet K n τ ^ (∑ a, (σ τ).natW a) =
    dualSubst K ι n F.1 * ∏ τ, frDet K n τ ^ (-(σ τ).dual.detShift - (σ τ).detShift).toNat
def DefNode (m : ℕ) : Node → Prop
  | .top j => j ≤ m
  | .grid i j => i ≤ m ∧ j = m
  | .core _ => False
def DefPair (m : ℕ) : Pair T → Prop
  | .top _ j => j + 1 ≤ m
  | .chi i j => i + 1 ≤ m ∧ j = m
  | _ => False
def opp : Pair T → (ℂ →+* ℂ)
  | .chi _ _ => starRingEnd ℂ
  | .core _ => starRingEnd ℂ
  | _ => RingHom.id ℂ
def period (δ : ℂ) (τ : D.what₂.Tau) : ℂ := δ / (Real.sqrt (2 * Real.pi * ‖tauE D τ D.host.xi0‖) : ℂ)
variable {L : LevCh D T} {sc : Consts} (G : ChiGrid.GridData L sc)
def listedWt (X : Node) (τ : D.what₂.Tau) : DomWeight (G.V X).rank := wtOf _ (entries (Node.par D sc.cGap X τ))
def wt : ∀ X : Node, D.what₂.Tau → DomWeight (G.V X).rank
  | .grid i j, τ => (listedWt G (.grid i j) τ).dual
  | .core i, τ => listedWt G (.core i) τ
  | .top j, τ => listedWt G (.top j) τ
def nuEnd (p : Pair T) (τ : D.what₂.Tau) : ℕ :=
  if h : (G.V p.small).rank - 1 < (G.V p.big).rank then (wt G p.big τ).natW ⟨_, h⟩ else 0
def fockDeg (p : Pair T) (τ : D.what₂.Tau) : ℕ := ∑ a, (wt G p.big τ).natW a
def WtOK (p : Pair T) : Prop :=
  (∀ τ, IsHC (G.V p.small).rank (Node.par D sc.cGap p.small τ) ∧ IsHC (G.V p.big).rank (Node.par D sc.cGap p.big τ)) ∧
    JetInVV ℂ (wt G p.small) (wt G p.big) (nuEnd G p)
def fvar : ∀ p : Pair T, DVar D.what₂.Tau (G.V p.small).rank (G.V p.big).rank → FVar D (G.pT p).rank (G.pS p).rank
  | .chi _ _, k => (k.1, k.2.2, k.2.1)
  | .mu _ _ _, k => k
  | .core _, k => (k.1, k.2.2, k.2.1)
  | .top _ _, k => k
abbrev FinPt (X : Node) : Type := GfC (G.V X)
abbrev VertexFrames : Type := ∀ X : Node, D.what₂.Tau → Matrix (Fin (G.V X).rank) (Fin (G.V X).rank) ℂ
structure FinDatum (t : T) (p : Pair T) where

  P : Finset (Pl D.host.E)

  P_over : ∀ w ∈ P, w.under (𝓞 D.host.F) ∈ G.pl.S0 ∨ ∃ w' ∈ L.Q t, w.under (𝓞 D.host.F) = w'.under (𝓞 D.host.F)

  e : AE D

  e_is : IsIdemSum e P

  fn : WO (G.pS p) (G.pT p) → ℂ

  sb : IsSBHalf e (latO (G.pS p) (G.pT p) (G.latS p : Set _) (G.latT p : Set _) fun _ => True) fn

  z : GA D (G.pS p)

  z_cen : ∃ c : AE D, mt _ z = c • (1 : Matrix _ _ (AE D))

  z_supp : ∃ (P' : Finset (Pl D.host.E)) (e' : AE D), IsIdemSum e' P' ∧ SuppAt e' _ z ∧ ∀ w ∈ P',
    FractionalIdeal.count D.host.E w D.host.AA ≠ 0 ∨ FractionalIdeal.count D.host.E w D.host.AAbar ≠ 0
theorem halfInd_congr {m n : ℕ} {e : AE D} {Λ Λ' : AddSubgroup (Mx D m n)} {x y : Mx D m n}
    (h : (x ∈ Λ ∧ IsHalf e x) ↔ (y ∈ Λ' ∧ IsHalf e y)) : halfInd e Λ x = halfInd e Λ' y := by
  unfold halfInd
  by_cases h1 : x ∈ Λ ∧ IsHalf e x
  · rw [if_pos h1, if_pos (h.1 h1)]
  · rw [if_neg h1, if_neg (h.not.1 h1)]
def FinDatum.ind (t : T) (p : Pair T) (P : Finset (Pl D.host.E))
    (h : ∀ w ∈ P, w.under (𝓞 D.host.F) ∈ G.pl.S0 ∨ ∃ w' ∈ L.Q t, w.under (𝓞 D.host.F) = w'.under (𝓞 D.host.F))
    (e : AE D) (he : IsIdemSum e P) : FinDatum G t p where
  P := P
  P_over := h
  e := e
  e_is := he
  fn := halfInd e (latO (G.pS p) (G.pT p) (G.latS p : Set _) (G.latT p : Set _) fun _ => True)
  sb := by
    refine ⟨fun x hx => ?_, 1, one_pos, fun u hu hu' x => ?_, fun x hx => ?_⟩
    · by_contra h; exact hx (if_neg fun h' => h h'.2)
    · rw [one_smul]
      have h1 : IsHalf e (x + u) ↔ IsHalf e x := forall₂_congr fun i j => by
        rw [Matrix.add_apply, mul_add, hu' i j, add_left_inj]
      exact halfInd_congr (and_congr (AddSubgroup.add_mem_cancel_right _ hu) h1)
    · rw [one_smul]; by_contra h; exact hx (if_neg fun h' => h h'.1)
  z := 1
  z_cen := ⟨1, by simp [Formalism.L2.Theta.mt]⟩
  z_supp := ⟨∅, 0, ⟨⟨0, by simp, by simp⟩, by simp⟩, fun i j => by simp [Formalism.L2.Theta.mt], by simp⟩
def FinDatum.vacuum (t : T) (p : Pair T) : FinDatum G t p :=
  FinDatum.ind G t p ∅ (by simp) 0 ⟨⟨0, by simp, by simp⟩, by simp⟩
variable {G} (W : G.Weil)
def FinDatum.IsTheta {t : T} {p : Pair T} (d : FinDatum G t p) (ΛS : Submodule (𝓞 D.host.E) (Fin (G.pS p).rank → D.host.E))
    (ΛT : Submodule (𝓞 D.host.E) (Fin (G.pT p).rank → D.host.E)) (f₀ f : WO (G.pS p) (G.pT p) → ℂ) : Prop :=
  IsThetaAt W.ψ (symplO _ _) (heisO W.ψ _ _) d.e (latO (G.pS p) (G.pT p) (ΛS : Set _) (ΛT : Set _) fun _ => True) 1 f₀ d.fn f
def FinDatum.vec {t : T} {p : Pair T} (d : FinDatum G t p) (ΛS : Submodule (𝓞 D.host.E) (Fin (G.pS p).rank → D.host.E))
    (ΛT : Submodule (𝓞 D.host.E) (Fin (G.pT p).rank → D.host.E)) (f₀ : WO (G.pS p) (G.pT p) → ℂ) : WO (G.pS p) (G.pT p) → ℂ :=
  W.om p (d.z, 1) (Classical.epsilon (d.IsTheta W ΛS ΛT f₀))
def kerFin (p : Pair T) (f : WO (G.pS p) (G.pT p) → ℂ) (x : FinPt G p.small) (y : FinPt G p.big) : ℂ := W.ker p f x y
def fockIn (B : VertexFrames G) (p : Pair T) (f : WO (G.pS p) (G.pT p) → ℂ) :
    PolF D (G.pT p).rank (G.pS p).rank →ₗ[ℂ] (WO (G.pS p) (G.pT p) → ℂ) :=
  pureTensorO W.ψ W.θ _ _ (G.cartS W.cart p) (G.onT W.cart p) (G.onS B p) (G.onT B p) f
def jetTab (B : VertexFrames G) (p : Pair T) (f : WO (G.pS p) (G.pT p) → ℂ) (x : FinPt G p.small) (y : FinPt G p.big)
    (k : DVar D.what₂.Tau (G.V p.small).rank (G.V p.big).rank →₀ ℕ) : ℂ :=
  kerFin W p (fockIn W B p f (monomial (k.mapDomain (fvar G p)) 1)) x y
def fockComp (B : VertexFrames G) (p : Pair T) (f : WO (G.pS p) (G.pT p) → ℂ) (x : FinPt G p.small) (y : FinPt G p.big) :
    VV ℂ (wt G p.small) →ₗ[ℂ] VV ℂ (wt G p.big) :=
  jetOp _ _ (jetTab W B p f x y) (nuEnd G p)
def Off (S : Finset ℕ) (w : Pl D.host.E) : Prop := ∀ q ∈ S, (q : 𝓞 D.host.E) ∉ w.asIdeal
def UnrIdem (χ : (AE D)ˣ →* Circle) (e : AE D) : Prop :=
  ∀ x : (AE D)ˣ, e * x + (1 - e) = x → finPart D (x : AE D) ∈ intAE D → finPart D ((x⁻¹ : (AE D)ˣ) : AE D) ∈ intAE D → χ x = 1
variable (G) in

def topEmb : Matrix (Fin (G.V (.top D.R.m)).rank) (Fin (G.V (.grid D.R.m D.R.m)).rank) (AE D) :=
  (frameMat _ _ G.sp.topDec.ι).map (incA D)
variable (G) in

def topVec : Fin (G.V (.top D.R.m)).rank → AE D := fun i => incA D (G.sp.topDec.a i 0)
variable (G) in

structure Std (U : Set T) where

  S : Finset ℕ

  prime : ∀ q ∈ S, q.Prime

  off : ∀ w : Pl D.host.E, Off S w → w.under (𝓞 D.host.F) ∉ G.pl.S0 ∧
    (∀ t ∈ U, ∀ w' ∈ L.Q t, w.under (𝓞 D.host.F) ≠ w'.under (𝓞 D.host.F)) ∧
    ((D.host.condN * D.host.g 0 * D.host.g 1 * Ideal.absNorm D.host.ccK : ℕ) : 𝓞 D.host.E) ∉ w.asIdeal

  unr : ∀ w : Pl D.host.E, Off S w → ∀ e, Formalism.L2.NTheta.IsIdemAt e w → ∀ t ∈ U, ∀ j, 1 ≤ j → j ≤ D.R.m → UnrIdem (L.mu t j) e

  fr : ∀ X : Node, GL (Fin (G.V X).rank) D.host.E

  fr_on : ∀ X, DefNode D.R.m X → Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) (fr X).1 * (G.V X).gram * (fr X).1 = 1

  u : ∀ X : Node, FinPt G X

  u_supp : ∀ X, DefNode D.R.m X → ∃ (P : Finset (Pl D.host.E)) (e : AE D),
    IsIdemSum e P ∧ SuppAt e _ (u X).1 ∧ ∀ w ∈ P, Off S w

  u_lat : ∀ X, DefNode D.R.m X → ∀ v, v ∈ Formalism.L2.Herm.hatL (F := D.host.F) (colLat (fr X)) ↔
    (Formalism.IndefR.Lev.finE (G.V X) (u X).1).1 *ᵥ v ∈ Formalism.L2.Herm.hatL (F := D.host.F) (G.Λ X)

  fr_top : ∀ i (k : Fin (G.V (.grid D.R.m D.R.m)).rank), (fr (.top D.R.m)).1 i (Formalism.L2.Col.Br.iC G.sp.topDec.rank.symm k) =
    (frameMat _ _ G.sp.topDec.ι * (fr (.grid D.R.m D.R.m)).1) i k

  fr_last : ∀ i, (fr (.top D.R.m)).1 i (Formalism.L2.Col.Br.iL G.sp.topDec.rank.symm) = G.sp.topDec.a i 0

  u_top : HMul.hMul (mt (G.V (.top D.R.m)) (u (.top D.R.m)).1) (topEmb G) =
    HMul.hMul (topEmb G) (mt (G.V (.grid D.R.m D.R.m)) (u (.grid D.R.m D.R.m)).1)

  u_last : mt (G.V (.top D.R.m)) (u (.top D.R.m)).1 *ᵥ topVec G = topVec G
namespace Std
variable {U : Set T} (N : Std G U)
def frC : VertexFrames G := fun X τ => (N.fr X).1.map (tauE D τ)
def latS : ∀ p : Pair T, Submodule (𝓞 D.host.E) (Fin (G.pS p).rank → D.host.E)
  | .chi i j => colLat (N.fr (.grid (i + 1) j))
  | .mu _ i j => colLat (N.fr (.grid i j))
  | .core i => colLat (N.fr (.core (i + 1)))
  | .top _ j => colLat (N.fr (.top j))
def latT : ∀ p : Pair T, Submodule (𝓞 D.host.E) (Fin (G.pT p).rank → D.host.E)
  | .chi i j => colLat (N.fr (.grid i j))
  | .mu _ i j => colLat (N.fr (.grid i (j + 1)))
  | .core i => colLat (N.fr (.core i))
  | .top _ j => colLat (N.fr (.top (j + 1)))
end Std
structure Normal {U : Set T} (N : Std G U) where

  δ : ℂ

  crv : Formalism.MainNotions.StandardLatticesGL3.Crv D D.host.ccK δ

  t0 : ℂ

  pt0 : Formalism.MainNotions.GL3Theta.IsTwoTorsionPointUnkilled D (Formalism.MainNotions.TaylorLogMetric.lamOf D D.host.ccK δ) t0

  e0 : ∀ p : Pair T, Formalism.MainNotions.TaylorLogMetric.VC D (G.pS p).rank (G.pT p).rank → ℂ

  e0_is : ∀ p, DefPair D.R.m p → Formalism.MainNotions.StandardLatticesGL3.oddE0 D D.host.ccK δ t0 _ _ (e0 p)

  vac : ∀ p : Pair T, WO (G.pS p) (G.pT p) → ℂ

  vac_is : ∀ p, DefPair D.R.m p →
    IsVacO W.ψ W.θ _ _ (G.cartS W.cart p) (G.onT W.cart p) (N.latS p : Set _) (N.latT p : Set _) (vac p)

  c0 : Pair T → ℂˣ

  kernelNorm_constant_spec : ∀ p, DefPair D.R.m p → ∀ k : FVar D (G.pT p).rank (G.pS p).rank →₀ ℕ,
    fockIn W N.frC p (vac p) (monomial k 1) 0 =
      c0 p * opp p ((k.prod fun v n => period δ v.1 ^ n) * Formalism.MainNotions.GL3Theta.applyAt0 D (monomial k 1) (e0 p))

  free : ∀ t t' j, e0 (.top t j) = e0 (.top t' j) ∧ vac (.top t j) = vac (.top t' j) ∧ c0 (.top t j) = c0 (.top t' j)
namespace Normal
variable {W} {U : Set T} {N : Std G U} (Z : Normal W N) {t : T} {p : Pair T}
def vec (d : FinDatum G t p) : WO (G.pS p) (G.pT p) → ℂ := d.vec W (N.latS p) (N.latT p) (Z.vac p)
def HasVec (d : FinDatum G t p) : Prop := ∃ f, d.IsTheta W (N.latS p) (N.latT p) (Z.vac p) f
def scal (c : D.what₂.Tau → ℂ) (p : Pair T) : ℂ :=
  ((Z.c0 p)⁻¹ : ℂˣ) * ∏ τ, opp p (c τ / period Z.δ τ) ^ fockDeg G p τ
def kkMap (c : D.what₂.Tau → ℂ) (d : FinDatum G t p) (x : FinPt G p.small) (y : FinPt G p.big) :
    VV ℂ (wt G p.small) →ₗ[ℂ] VV ℂ (wt G p.big) :=
  Z.scal c p • fockComp W N.frC p (Z.vec d) (x * N.u _) (y * N.u _)
def kkFr (c : D.what₂.Tau → ℂ) (d : FinDatum G t p) (x : FinPt G p.small) (y : FinPt G p.big) :
    VV ℂ (wt G p.small) →ₗ[ℂ] VV ℂ (wt G p.big) :=
  rhoVr (tauE D) (wt G p.big) (N.fr _) ∘ₗ Z.kkMap c d x y ∘ₗ rhoVr (tauE D) (wt G p.small) (N.fr _)⁻¹
open Classical in

def kkIn (c : D.what₂.Tau → ℂ) (d : FinDatum G t p) (x : FinPt G p.small) (y : FinPt G p.big) :
    Matrix (VVIdx (wt G p.big)) (VVIdx (wt G p.small)) ℂ :=
  LinearMap.toMatrix (bVV ℂ _) (bVV ℂ _) (Z.kkMap c d x y)
def kk (d : FinDatum G t p) (x : FinPt G p.small) (y : FinPt G p.big) :
    Matrix (VVIdx (wt G p.big)) (VVIdx (wt G p.small)) ℂ := Z.kkIn 1 d x y
def IsRatIn (c : D.what₂.Tau → ℂ) (d : FinDatum G t p) (x : FinPt G p.small) (y : FinPt G p.big) : Prop :=
  ∀ a b, Z.kkIn c d x y a b ∈ Set.range D.what₂.embLL
def IsRatAt (d : FinDatum G t p) (x : FinPt G p.small) (y : FinPt G p.big) : Prop := Z.IsRatIn 1 d x y
end Normal
example : ((wtOf 2 {3 / 2, -1 / 2}).w 0 : ℚ) = 1 := by
  have h : ({3 / 2, -1 / 2} : Finset ℚ).card = 2 := by decide +kernel
  rw [wtOf_cast h (by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨1, by norm_num⟩
    · exact ⟨-1, by rw [Finset.mem_singleton.1 hx]; norm_num⟩), highestWeight,
    descEnum_unique h (f := ![3 / 2, -1 / 2]) (by decide +kernel) (by decide +kernel)]
  norm_num
example (i j : ℕ) : opp (.chi i j : Pair T) Complex.I = -Complex.I := Complex.conj_I
end GlobalTheory.FunObj


