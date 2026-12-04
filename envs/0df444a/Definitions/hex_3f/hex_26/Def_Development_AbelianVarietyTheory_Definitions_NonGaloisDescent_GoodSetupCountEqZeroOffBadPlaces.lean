-- Prove2me | Definitions.hex_3f.hex_26.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GoodSetupCountEqZeroOffBadPlaces
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GoodSetupCountEqZeroOffBadPlaces
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T08:30:21.605495+00:00
-- url     : https://prove2.me/theorems/3f26f390-e1c4-5268-925a-3f9c039f4983
-- title:
--   Good Setup Count Eq Zero Off Bad Places
-- statement:
--   Definitions and structural lemmas for Good Setup Count Eq Zero Off Bad Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/GoodSetupCountEqZeroOffBadPlaces.lean

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleEmptyOfGood
import Definitions.hex_29.hex_12.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsSplitOfMemAdmissibleConjugatePairPlaces
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_bf.hex_1d.Thm_GlobalTheory_Mem_Base_hostField_le_fixedField
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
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
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum
  IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries
open Formalism.IndefR.Links (PolF Vc Wc)
open Neutral.B1 (Ideles)
open GlobalTheory.HeckeGal (Gab toAb IsGlobalArtin)
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx)
open Formalism.L2.Host (embLL0)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
namespace GlobalTheory.SeriesTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
variable (X) in

def sideEmb (i : X.Tw) (b : Bool) : ↥D.LL0 →+* FractionRing (X.O i) :=
  (IsFractionRing.map (A := X.O0 i) (B := X.O i) (K := FractionRing (X.O0 i)) (L := FractionRing (X.O i))
    (X.O_inj i)).comp (if b then X.emb0 i else X.emb0b i)
def labLL0 (D : D7) (τ : D.what₂.Tau) : D.host.E →+* ↥D.LL0 :=
  (Links.labLL D τ).codRestrict D.LL0 fun _ => D.hostField_le_fixedField _
structure Setup (X : NTw D.R D.host D.what₂ D.LL0 N) : Type 1 where

  rc : Recip D N.Om

  ch : X.Tw → Set (Pl D.host.E)

  bad : X.Tw → ℕ

  e : ∀ i, Bool → (FractionRing (X.O i) →+* ℂ)

  ek : ∀ i, Bool → ∀ k, FractionRing (X.Ok i k) →+* ℂ

  B : X.Tw → ∀ j : Fin D.R.m, Bool → Base (Vc D j) (Wc D j)

  om : X.Tw → ∀ j : Fin D.R.m, Bool → ((AE D)ˣ →* Circle) → PairRep (Vc D j) (Wc D j)

  Cl : X.Tw → Fin D.R.m → Bool → Twist D Circle → Type
  [finCl : ∀ i j b t, Fintype (Cl i j b t)]
  rep : ∀ i j b t, Cl i j b t → GA D (Vc D j)

  β : ∀ (j : Fin D.R.m) (P : Pl D.host.E), DetBases (kP P) (Wc D j).rank (Vc D j).rank

  eG : ∀ i j b, G0g N ≃* G0 (B i j b).G.Pg (Wc D j).rank
attribute [instance] Setup.finCl
namespace Setup
variable (ρ : Setup X) (i : X.Tw) (j : Fin D.R.m) (b : Bool)
def eO : X.O i →+* ℂ := (ρ.e i b).comp (algebraMap _ _)
def eOk (k : ℕ) : X.Ok i k →+* ℂ := (ρ.ek i b k).comp (algebraMap _ _)
def tw (k : ℕ) (Q : Finset (Pl D.host.E)) (ψ : G D.host.E N.Om →* (X.Ok i k)ˣ) : Twist D Circle :=
  twistOf ρ.rc (ρ.eOk i b k) (ρ.ch i) Q ψ
abbrev lat (O : Subring ℂ) (h : GA D (Vc D j)) : Submodule O (PolF D (Wc D j).rank (Vc D j).rank) :=
  (ρ.B i j b).coefLat (embLL0 D) (labLL0 D) O (finPt _ h)
structure IsDatum (s : Finset (Pl D.host.E)) (h : GA D (Vc D j)) (P : PolF D (Wc D j).rank (Vc D j).rank) : Prop where
  split : SplitSet s
  off : ∀ v ∈ s, ((ρ.bad i : ℕ) : 𝓞 D.host.E) ∉ v.asIdeal
  fin : h ∈ GfC (Vc D j)
  supp : SuppAt (idem s) (Vc D j) h
  mem : P ∈ ρ.lat i j b (ρ.eO i b).range h
abbrev theta (h : GA D (Vc D j)) (P : PolF D (Wc D j).rank (Vc D j).rank) : GA D (Wc D j) → ℂ :=
  (ρ.B i j b).theta (ρ.om i j b 1) h P
abbrev gens (k : ℕ) (Q : Finset (Pl D.host.E)) (ψ : G D.host.E N.Om →* (X.Ok i k)ˣ) (h : GA D (Vc D j))
    (P : PolF D (Wc D j).rank (Vc D j).rank) : Set (GA D (Wc D j) → ℂ) :=
  (ρ.B i j b).genSet (ρ.om i j b 1) (ρ.tw i b k Q ψ) h P
abbrev mt (k : ℕ) (Q : Finset (Pl D.host.E)) (ψ : G D.host.E N.Om →* (X.Ok i k)ˣ) :
    Submodule (ρ.eOk i b k).range (Bridge.Gf (Vc D j) → PolF D (Wc D j).rank (Vc D j).rank) :=
  (ρ.B i j b).mtLat (embLL0 D) (labLL0 D) (ρ.eOk i b k).range (ρ.tw i b k Q ψ)
abbrev sum (k : ℕ) (Q : Finset (Pl D.host.E)) (ψ : G D.host.E N.Om →* (X.Ok i k)ˣ) :
    (Bridge.Gf (Vc D j) → PolF D (Wc D j).rank (Vc D j).rank) →ₗ[ℂ] (GA D (Wc D j) → ℂ) :=
  (ρ.B i j b).classSum (ρ.om i j b (ρ.tw i b k Q ψ).chi) (ρ.tw i b k Q ψ) (ρ.rep i j b (ρ.tw i b k Q ψ))
abbrev xi (Y : NExp D.R D.host D.what₂ D.LL0 N X) (Q : Finset (Pl D.host.E)) (M : ℕ) (h : GA D (Vc D j))
    (P : PolF D (Wc D j).rank (Vc D j).rank) (a : ↥(half (ρ.ch i) (admissibleConjugatePairPlaces X i Q M)) → ZMod (X.l i ^ M)) : GA D (Wc D j) → ℂ :=
  (ρ.B i j b).xiCoef (ρ.om i j b 1) (univOf Y i (admissibleConjugatePairPlaces X i Q M) M ρ.rc) (half (ρ.ch i) (admissibleConjugatePairPlaces X i Q M))
    (Base.univFam (univOf Y i (admissibleConjugatePairPlaces X i Q M) M ρ.rc) (ρ.β j)) h P a
abbrev levK : Subgroup (GA D (Wc D j)) := Lev.levG (Wc D j) (ρ.B i j b).F.βT (Lev.flag1L (ρ.B i j b).G.levT)
structure Good : Prop where
  rc : ρ.rc.Good
  ch : ∀ i, IsChoice (ρ.ch i)
  bad_ne : ∀ i, ρ.bad i ≠ 0

  goodSetup_bad_mem_badPlaces : ∀ i, ∀ P ∈ X.S0 i, ((ρ.bad i : ℕ) : 𝓞 D.host.E) ∈ P.asIdeal

  goodSetup_badPlaces_conj : ∀ i, ∀ P ∈ X.S0 i, ∀ P', IsConjPl D.host P P' → P' ∈ X.S0 i
  goodSetup_placesOverTwo_subset : ∀ i, placesOver D.host.E 2 ⊆ ↑(X.S0 i)
  goodSetup_count_eq_zero_off_badPlaces : ∀ i P, P ∉ X.S0 i → FractionalIdeal.count D.host.E P D.host.AA = 0

  e_LL0 : ∀ i b x, ρ.e i b (sideEmb X i b x) = embLL0 D x
  ek_e : ∀ i b k (x : X.O i), ρ.eOk i b k (algebraMap (X.O i) (X.Ok i k) x) = ρ.eO i b x
  base : ∀ i j b, (ρ.B i j b).Good

  latS : ∀ i j b, Lev.IsBaseFrame (Vc D j) (ρ.B i j b).F.βS (ρ.B i j b).F.ΛS 1
  latT : ∀ i j b, Lev.IsBaseFrame (Wc D j) (ρ.B i j b).F.βT (ρ.B i j b).F.ΛT 1

  Pg : ∀ i j b, ∀ P ∈ (ρ.B i j b).G.Pg, ∃ k, P ∈ placesOver D.host.E (D.host.g k)

  delta : ∀ i j b, (ρ.B i j b).de = twistOf ρ.rc ((ρ.eO i b).comp (algebraMap (X.O0 i) (X.O i))) (ρ.ch i) (X.pD i)
    (Formalism.MainNotions.BlochKatoReduction.Gen.psiAt b (X.delta i))
  weil : ∀ i j b (t : Twist D Circle), t.Good → (ρ.B i j b).IsWeil t.chi (ρ.om i j b t.chi)
  classes : ∀ i j b (t : Twist D Circle), t.Good → (ρ.B i j b).admitted t.Q →
    IsClassSystem (Vc D j) ((ρ.B i j b).levJ t) (ρ.rep i j b t)
end Setup
section Read
variable (ρ : Setup X) (Y : NExp D.R D.host D.what₂ D.LL0 N X) (i : X.Tw) (j : Fin D.R.m) (b : Bool)
abbrev Rd : Type := Y.Fm i ((j : ℕ) + 1) b →ₛₗ[ρ.e i b] (GA D (Wc D j) → ℂ)
variable {ρ Y i j b} (rd : Rd ρ Y i j b)
theorem rd_smul (a : X.O i) (f : Y.Fm i ((j : ℕ) + 1) b) : rd (a • f) = ρ.eO i b a • rd f := by
  rw [← algebraMap_smul (FractionRing (X.O i)) a f, map_smulₛₗ]
  rfl
def rdK (hρ : ρ.Good) (k : ℕ) : X.Ok i k ⊗[X.O i] Y.Fm i ((j : ℕ) + 1) b →ₛₗ[ρ.eOk i b k] (GA D (Wc D j) → ℂ) :=
  let φ : X.Ok i k ⊗[X.O i] Y.Fm i ((j : ℕ) + 1) b →+ (GA D (Wc D j) → ℂ) := TensorProduct.liftAddHom
    { toFun := fun a => (DistribSMul.toAddMonoidHom _ (ρ.eOk i b k a)).comp rd.toAddMonoidHom
      map_zero' := by ext; simp
      map_add' := fun _ _ => by ext; simp [add_mul] }
    fun c a f => by
      change ρ.eOk i b k (c • a) • rd f = ρ.eOk i b k a • rd (c • f)
      rw [rd_smul, Algebra.smul_def c a, map_mul, hρ.ek_e, smul_smul, mul_comm]
  { toFun := φ
    map_add' := φ.map_add
    map_smul' := fun c x => by
      induction x using TensorProduct.induction_on with
      | zero => rw [smul_zero, map_zero, smul_zero]
      | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]
      | tmul a f =>
        change ρ.eOk i b k (c • a) • rd f = ρ.eOk i b k c • ρ.eOk i b k a • rd f
        rw [smul_eq_mul, map_mul, mul_smul] }
def Faithful : Prop :=
  ∀ (n : ℕ) (v : Fin n → Y.Fm i ((j : ℕ) + 1) b), LinearIndependent (FractionRing (X.O i)) v → LinearIndependent ℂ fun c => rd (v c)
variable {rd}
end Read
section Comparison₂
variable (X) in

def InRange (i : X.Tw) (Q : Finset (Pl D.host.E)) : Prop :=
  (∀ P ∈ Q, IsSplitPl D.host P) ∧ ClsQ (D := D) Q ∧ Disjoint Q (X.S0 i)
def normProd (s : Finset (Pl D.host.E)) : ℕ := ∏ v ∈ s, Ideal.absNorm v.asIdeal
open Classical in

def grpSum (Y : NExp D.R D.host D.what₂ D.LL0 N X) {i : X.Tw} {j : ℕ} {b : Bool} (ch : Set (Pl D.host.E))
    (Q : Finset (Pl D.host.E)) (M : ℕ) (x : (↥(half ch (admissibleConjugatePairPlaces X i Q M)) → ZMod (X.l i ^ M)) → Y.Fm i j b) :
    Y.Fm i j b ⊗[X.O i] AddMonoidAlgebra (X.O i) (DelQM D.host (X.l i) Q M) :=
  ∑ a, x a ⊗ₜ[X.O i] AddMonoidAlgebra.single (spread Y i Q M ch a) (1 : X.O i)
variable {ρ : Setup X} (hρ : ρ.Good) (Y : NExp D.R D.host D.what₂ D.LL0 N X) {i : X.Tw} {j : Fin D.R.m} {b : Bool}
  (rd : Rd ρ Y i j b)
structure CellTie where

  supp : Y.Dat i ((j : ℕ) + 1) b → Finset (Pl D.host.E)
  cls : Y.Dat i ((j : ℕ) + 1) b → GA D (Vc D j)
  coef : Y.Dat i ((j : ℕ) + 1) b → PolF D (Wc D j).rank (Vc D j).rank

  rdV : ∀ k Q ψ, Y.MtV i ((j : ℕ) + 1) b k Q ψ →ₛₗ[ρ.ek i b k] (Bridge.Gf (Vc D j) → PolF D (Wc D j).rank (Vc D j).rank)

  U_eq : ∀ g, ρ.eG i j b g ∈ (ρ.B i j b).G.P.H ↔ g ∈ Y.U

  psiU_eq : ∀ (u : Y.U) hu, (((ρ.B i j b).G.P.chi ⟨ρ.eG i j b u, hu⟩ : ℂˣ) : ℂ) = ρ.e i b (Y.psiU i b u : (FractionRing (X.O i))ˣ)

  dat : ∀ d, ρ.IsDatum i j b (supp d) (cls d) (coef d)

  dat_onto : ∀ s h P, ρ.IsDatum i j b s h P → ρ.theta i j b h P ∈ Set.range rd → ∃ d, supp d = s ∧ cls d = h ∧ coef d = P

  lev_iff : ∀ d v, v ∈ Y.lev i _ b d ↔ ((normProd (supp d) : ℕ) : 𝓞 D.host.E) ∈ v.asIdeal

  th_eq : ∀ d, rd (Y.th i _ b d) = ρ.theta i j b (cls d) (coef d)

  thPsi_iff : ∀ k Q ψ, TwOK i k Q ψ → ∀ d x,
    x ∈ Y.thPsi i _ b k Q ψ d ↔ rdK rd hρ k x ∈ ρ.gens i j b k Q ψ (cls d) (coef d)

  thU_eq : ∀ Q M d, InRange X i Q → ∀ x, (∀ a, rd (x a) = ρ.xi i j b Y Q M (cls d) (coef d) a) →
    Y.thU i _ b Q M d = grpSum Y (ρ.ch i) Q M x

  thU_off : ∀ Q M d, ¬ (InRange X i Q ∧ ∀ a, ρ.xi i j b Y Q M (cls d) (coef d) a ∈ Set.range rd) → Y.thU i _ b Q M d = 0

  rdV_inj : ∀ k Q ψ, TwOK i k Q ψ → Function.Injective (rdV k Q ψ)

  mtLat_iff : ∀ k Q ψ, TwOK i k Q ψ → ∀ F, F ∈ ρ.mt i j b k Q ψ ↔ ∃ f ∈ Y.MtLat i _ b k Q ψ, rdV k Q ψ f = F

  thP_eq : ∀ k Q ψ, TwOK i k Q ψ → ∀ f, ρ.sum i j b k Q ψ (rdV k Q ψ f) ∈ Set.range (rdK rd hρ k) →
    rdK rd hρ k (Y.thP i _ b k Q ψ f) = ρ.sum i j b k Q ψ (rdV k Q ψ f)
variable {Y}
def RatBase : Prop := ∀ s h P, ρ.IsDatum i j b s h P → ρ.theta i j b h P ∈ Set.range rd
def RatTwist : Prop := ∀ k Q ψ, TwOK i k Q ψ → ClsQ (D := D) Q → ∀ s h P, ρ.IsDatum i j b s h P →
  ρ.gens i j b k Q ψ h P ⊆ Set.range (rdK rd hρ k)
def RatUniv : Prop := ∀ Q M, InRange X i Q → ∀ s h P, ρ.IsDatum i j b s h P →
  (∀ v ∈ Q, ((normProd s : ℕ) : 𝓞 D.host.E) ∉ v.asIdeal) → ∀ a, ρ.xi i j b Y Q M h P a ∈ Set.range rd
def Rat : Prop := RatBase rd ∧ RatTwist hρ rd ∧ RatUniv rd
def ActRead : Prop := ∀ (g : G0g N) (κ : GA D (Wc D j)),
  Lev.IsLevelLift (Wc D j) (ρ.B i j b).F.βT (ρ.B i j b).G.levT (ρ.eG i j b g) κ →
    ∀ f x, rd (Y.actG i _ b g f) x = rd f (x * κ)
def HeckeRead : Prop := ∀ k P, HkIdx i k P → ∀ (α : GA D (Wc D j)) (R : Finset (GA D (Wc D j))) (z : (AE D)ˣ),
  Links.IsHeckeAt (Wc D j) P k α → Bridge.IsDC (ρ.levK i j b) α R → IsDetAt (idemAt P) (Wc D j) α z →
    ∀ f x, rd (Y.hkF i _ b k P f) x = (((ρ.B i j b).mu z : Circle) : ℂ)⁻¹ *
      (((normV P : ℕ) : ℂ) ^ (k * ((Vc D j).rank / 2)))⁻¹ * ∑ γ ∈ R, rd f (x * γ)
namespace CellTie
variable {hρ rd} (T : CellTie hρ Y rd)
include T
end CellTie
variable (Y) in

abbrev Rds (ρ : Setup X) : Type := ∀ i j b, Rd ρ Y i j b
abbrev Comparison₂ (rd : Rds Y ρ) : Type := ∀ i j b, CellTie hρ Y (rd i j b)
end Comparison₂
end GlobalTheory.SeriesTie
end


