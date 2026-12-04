-- Prove2me | Definitions.hex_b8.hex_67.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PlaceCharacterEqReferenceIff
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PlaceCharacterEqReferenceIff
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T11:32:52.045873+00:00
-- url     : https://prove2.me/theorems/b867aaa9-5e3f-5fdb-8357-1181e2b69130
-- title:
--   Place Character Eq Reference Iff
-- statement:
--   Definitions and structural lemmas for Place Character Eq Reference Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/PlaceCharacterEqReferenceIff.lean

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Theorems.hex_f0.hex_1d.Thm_Formalism_BranchingDeterminantCap_VacLev_sharp
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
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
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links
open scoped InnerProductSpace
namespace GlobalTheory.Mem
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
def lvlForms {K : Type} [Field K] [NumberField K] [StarRing K] (S : CSD K) (r : Representation K G S.Forms)
    (P : Subgroup G) (ψ : P →* Kˣ) : Set S.Forms := {f | ∀ h : P, r (h : G) f = ((ψ h : Kˣ) : K) • f}
def intForms {K : Type} [Field K] [NumberField K] [StarRing K] (S : CSD K) : Set S.Forms :=
  {f | ∀ c, (f : S.Cl → S.V) c ∈ S.Nab c}
def intSpan (D : D7) {V : Type} [AddCommGroup V] [Module ℂ V] (s : Set V) : AddSubgroup V :=
  AddSubgroup.closure {y | ∃ a : 𝓞 D.what₂.LL, ∃ x ∈ s, y = D.what₂.embLL (a : D.what₂.LL) • x}
set_option genInjectivity false in
set_option genSizeOfSpec false in
set_option maxHeartbeats 2000000 in

structure SideTie (R : RealDat D A Ks) (F : Face D A) (tup : T → D.what₂.Tup) (b : Bool) {EE : Type} [NormedAddCommGroup EE]
    [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE] (S : RowSide D EE) where

  eE : EE →ₗ[ℂ] R.HE.H

  eE_range : LinearMap.range eE = (R.EEat (R.levR F b)).comap R.HE.e

  eE_norm : ∀ x, ‖eE x‖ ^ 2 = RealDat.nP F b * ‖x‖ ^ 2

  eA : ∀ t, S.Amb (tup t) →ₗ[ℂ] (R.HX t).H

  eA_range : ∀ t, LinearMap.range (eA t) =
    Submodule.span ℂ (R.jX t '' lvlForms (A.MtildeCSD t) (A.leftGroupActionRight t) (F.lvl b).P (F.lvl b).ψ)

  eA_norm : ∀ t x, ‖eA t x‖ ^ 2 = RealDat.nP F b * ‖x‖ ^ 2

  eOp_tie : ∀ t x (f : (A.MtildeCSD t).Forms), eA t x = R.jX t f →
    eA t (S.eOp (tup t) x) = R.jX t ((A.MtildeCSD t).gaOp (A.leftGroupActionRight t) (idemOf A.X) f)

  iota_tie : ∀ t x, eE (S.iota (tup t) x) = R.Th t (eA t x)

  lat_tie : ∀ t, eA t '' (S.Mtilde (tup t)).carrier =
    R.jX t '' (lvlForms (A.MtildeCSD t) (A.leftGroupActionRight t) (F.lvl b).P (F.lvl b).ψ ∩ intForms (A.MtildeCSD t))
set_option genInjectivity false in
set_option genSizeOfSpec false in
set_option maxHeartbeats 2000000 in

structure RowsTieSum (R : RealDat D A Ks) (F : Face D A) (X0 : BaseLevelRowSide D) where

  tup : T → D.what₂.Tup

  tup_inj : Function.Injective tup

  tup_zero : tup A.μ0 = D.what₂.mu0

  muAt_tie : ∀ w, D.what₂.muAt w = tup (R.mu (D.plEq w))

  sharp : SideTie R F tup true (RowSide.sharp D)

  base : SideTie R F tup false X0.s

  ty : D.what₂.FT → A.fam.base.Ix

  ft_tie : ∀ σ, sharp.eE (D.what₂.onb σ) ∈ R.EEp (ty (D.what₂.ft σ))

  framedRowBaseTie : ∀ σ, base.eE (D.what₂.onb0 σ) ∈ R.EEp (ty (D.what₂.ft0 σ))

  eV : ∀ (i : Fin D.R.m) t, D.what₂.Mt (tup t) ((i : ℕ) + 1) →ₗ[ℂ] (R.HV i t).H

  eV_range : ∀ i t, LinearMap.range (eV i t) =
    Submodule.span ℂ (R.jV i t '' lvlForms (A.MtCSD i t) (A.leftGroupActionLift i t) F.P0 F.ψ0⁻¹)

  eV_norm : ∀ i t x, ‖eV i t x‖ ^ 2 = RealDat.nP F false * ‖x‖ ^ 2

  eV_rat : ∀ i t, Set.range (fun x => eV i t (D.what₂.jMt (tup t) ((i : ℕ) + 1) x)) =
    R.jV i t '' lvlForms (A.MtCSD i t) (A.leftGroupActionLift i t) F.P0 F.ψ0⁻¹

  eV_lat : ∀ i t, intSpan D (eV i t '' (D.what₂.MtLat (tup t) ((i : ℕ) + 1)).carrier) =
    intSpan D (R.jV i t '' (lvlForms (A.MtCSD i t) (A.leftGroupActionLift i t) F.P0 F.ψ0⁻¹ ∩ intForms (A.MtCSD i t)))

  eMt_tie : ∀ i t x (f : (A.MtCSD i t).Forms), eV i t x = R.jV i t f →
    eV i t (D.what₂.eMt (tup t) ((i : ℕ) + 1) x) = R.jV i t ((A.MtCSD i t).gaOp (A.leftGroupActionLift i t) (idemOf A.X) f)

  eW : ∀ i : Fin D.R.m, D.what₂.Mj ((i : ℕ) + 1) →ₗ[ℂ] (R.HW i (sg0 D A)).H

  eW_range : ∀ i, LinearMap.range (eW i) = (R.Wat i (sg0 D A) (R.levL F false (sg0 D A))).comap (R.HW i (sg0 D A)).e

  eW_norm : ∀ i x, ‖eW i x‖ ^ 2 = RealDat.nP F false * ‖x‖ ^ 2

  eW_lat : ∀ i, intSpan D (eW i '' (D.what₂.MjLat ((i : ℕ) + 1)).carrier) =
    intSpan D ((R.FW i).j (sg0 D A) '' ((R.FW i).Mj F.P0 F.ψ0⁻¹ (fun g => (idemOf A.X).coeff g) : Set _))

  theta_tie : ∀ i t x, eW i (D.what₂.thetaP (tup t) ((i : ℕ) + 1) x) = R.thG i t (eV i t x)

  isot_sum : ∀ (i : Fin D.R.m) π,
    (⨆ π', ⨆ (_ : ty π' = ty π), D.what₂.isot ((i : ℕ) + 1) π') = (R.Wp i (ty π)).comap (eW i)

  lam_tie : ∀ (i : Fin D.R.m) t π, D.what₂.isot ((i : ℕ) + 1) π ≠ ⊥ →
    D.what₂.lamP (tup t) ((i : ℕ) + 1) π = R.lam i t (ty π) A.v0

  etaJ_tie : ∀ (i : Fin D.R.m) w, D.what₂.muAt w ≠ D.what₂.mu0 → D.what₂.etaJ ((i : ℕ) + 1) w =
    A.fam.etaJ F.P0 F.ψ0 (R.toCx F).zs i (R.mu (D.plEq w)) (D.plEq w)
set_option genInjectivity false in
set_option genSizeOfSpec false in
set_option maxHeartbeats 2000000 in

structure RowsTie (R : RealDat D A Ks) (F : Face D A) (X0 : BaseLevelRowSide D) where

  tup : T → D.what₂.Tup

  tup_inj : Function.Injective tup

  tup_zero : tup A.μ0 = D.what₂.mu0

  muAt_tie : ∀ w, D.what₂.muAt w = tup (R.mu (D.plEq w))

  sharp : SideTie R F tup true (RowSide.sharp D)

  base : SideTie R F tup false X0.s

  ty : D.what₂.FT → A.fam.base.Ix

  ty_inj : Function.Injective ty

  ft_tie : ∀ σ, sharp.eE (D.what₂.onb σ) ∈ R.EEp (ty (D.what₂.ft σ))

  framedRowBaseTie : ∀ σ, base.eE (D.what₂.onb0 σ) ∈ R.EEp (ty (D.what₂.ft0 σ))

  eV : ∀ (i : Fin D.R.m) t, D.what₂.Mt (tup t) ((i : ℕ) + 1) →ₗ[ℂ] (R.HV i t).H

  eV_range : ∀ i t, LinearMap.range (eV i t) =
    Submodule.span ℂ (R.jV i t '' lvlForms (A.MtCSD i t) (A.leftGroupActionLift i t) F.P0 F.ψ0⁻¹)

  eV_norm : ∀ i t x, ‖eV i t x‖ ^ 2 = RealDat.nP F false * ‖x‖ ^ 2

  eV_rat : ∀ i t, Set.range (fun x => eV i t (D.what₂.jMt (tup t) ((i : ℕ) + 1) x)) =
    R.jV i t '' lvlForms (A.MtCSD i t) (A.leftGroupActionLift i t) F.P0 F.ψ0⁻¹

  eV_lat : ∀ i t, intSpan D (eV i t '' (D.what₂.MtLat (tup t) ((i : ℕ) + 1)).carrier) =
    intSpan D (R.jV i t '' (lvlForms (A.MtCSD i t) (A.leftGroupActionLift i t) F.P0 F.ψ0⁻¹ ∩ intForms (A.MtCSD i t)))

  eMt_tie : ∀ i t x (f : (A.MtCSD i t).Forms), eV i t x = R.jV i t f →
    eV i t (D.what₂.eMt (tup t) ((i : ℕ) + 1) x) = R.jV i t ((A.MtCSD i t).gaOp (A.leftGroupActionLift i t) (idemOf A.X) f)

  eW : ∀ i : Fin D.R.m, D.what₂.Mj ((i : ℕ) + 1) →ₗ[ℂ] (R.HW i (sg0 D A)).H

  eW_range : ∀ i, LinearMap.range (eW i) = (R.Wat i (sg0 D A) (R.levL F false (sg0 D A))).comap (R.HW i (sg0 D A)).e

  eW_norm : ∀ i x, ‖eW i x‖ ^ 2 = RealDat.nP F false * ‖x‖ ^ 2

  eW_lat : ∀ i, intSpan D (eW i '' (D.what₂.MjLat ((i : ℕ) + 1)).carrier) =
    intSpan D ((R.FW i).j (sg0 D A) '' ((R.FW i).Mj F.P0 F.ψ0⁻¹ (fun g => (idemOf A.X).coeff g) : Set _))

  theta_tie : ∀ i t x, eW i (D.what₂.thetaP (tup t) ((i : ℕ) + 1) x) = R.thG i t (eV i t x)

  isot_tie : ∀ (i : Fin D.R.m) π, D.what₂.isot ((i : ℕ) + 1) π = (R.Wp i (ty π)).comap (eW i)

  lam_tie : ∀ (i : Fin D.R.m) t π, D.what₂.isot ((i : ℕ) + 1) π ≠ ⊥ →
    D.what₂.lamP (tup t) ((i : ℕ) + 1) π = R.lam i t (ty π) A.v0

  etaJ_tie : ∀ (i : Fin D.R.m) w, D.what₂.muAt w ≠ D.what₂.mu0 → D.what₂.etaJ ((i : ℕ) + 1) w =
    A.fam.etaJ F.P0 F.ψ0 (R.toCx F).zs i (R.mu (D.plEq w)) (D.plEq w)
section Basic
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : CSD K) (r : Representation K G S.Forms)
def lvlSub (P : Subgroup G) (ψ : P →* Kˣ) : Submodule K S.Forms where
  carrier := lvlForms S r P ψ
  zero_mem' := fun h => by simp
  add_mem' := fun {f g} hf hg h => by rw [map_add, hf h, hg h, smul_add]
  smul_mem' := fun a f hf h => by rw [map_smul, hf h, smul_comm]
example : lvlForms S r ⊥ 1 = Set.univ := by
  refine Set.eq_univ_of_forall fun f h => ?_
  rw [Subgroup.mem_bot.1 h.2, map_one]; simp
example (P : Subgroup G) (h : P) (hr : r (h : G) = -1) (f : S.Forms) (hf : f ∈ lvlForms S r P 1) : f = 0 := by
  have h1 := hf h
  rw [hr] at h1
  have h2 : (2 : K) • f = 0 := by
    rw [two_smul]; nth_rewrite 1 [← neg_neg f]
    rw [neg_add_eq_zero]; simpa using h1
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
example {V : Type} [AddCommGroup V] [Module ℂ V] : intSpan D (∅ : Set V) = ⊥ := by simp [intSpan]
end Basic
namespace SideTie
variable {R : RealDat D A Ks} {F : Face D A} {tup : T → D.what₂.Tup} {b : Bool} {EE : Type} [NormedAddCommGroup EE]
  [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE] {S : RowSide D EE} (Y : SideTie R F tup b S)
end SideTie
section Fibre
variable {V H I J : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup H] [Module ℂ H]
example : (⨆ π : Bool, ⨆ (_ : (fun _ => ()) π = ()),
      (if π then LinearMap.range (LinearMap.inl ℂ ℂ ℂ) else LinearMap.range (LinearMap.inr ℂ ℂ ℂ))) = ⊤ ∧
    LinearMap.range (LinearMap.inl ℂ ℂ ℂ) ≠ ⊤ := by
  refine ⟨?_, fun h => ?_⟩
  · simp only [iSup_pos, iSup_bool_eq, if_true, Bool.false_eq_true, if_false]
    exact LinearMap.sup_range_inl_inr
  · obtain ⟨x, hx⟩ : ((0, 1) : ℂ × ℂ) ∈ LinearMap.range (LinearMap.inl ℂ ℂ ℂ) := h ▸ Submodule.mem_top
    simpa using congrArg Prod.snd hx
end Fibre
namespace RowsTieSum
variable {R : RealDat D A Ks} {F : Face D A} {X0 : BaseLevelRowSide D} (Y : RowsTieSum R F X0)
def Separated : Prop := Function.Injective Y.ty
theorem isot_eq_of_separated (h : Y.Separated) (i : Fin D.R.m) (π : D.what₂.FT) :
    D.what₂.isot ((i : ℕ) + 1) π = (R.Wp i (Y.ty π)).comap (Y.eW i) := by
  rw [← Y.isot_sum i π]
  simp only [(show Function.Injective Y.ty from h).eq_iff, iSup_iSup_eq_left]
def toRowsTie (h : Y.Separated) : RowsTie R F X0 where
  tup := Y.tup
  tup_inj := Y.tup_inj
  tup_zero := Y.tup_zero
  muAt_tie := Y.muAt_tie
  sharp := Y.sharp
  base := Y.base
  ty := Y.ty
  ft_tie := Y.ft_tie
  framedRowBaseTie := Y.framedRowBaseTie
  eV := Y.eV
  eV_range := Y.eV_range
  eV_norm := Y.eV_norm
  eV_rat := Y.eV_rat
  eV_lat := Y.eV_lat
  eMt_tie := Y.eMt_tie
  eW := Y.eW
  eW_range := Y.eW_range
  eW_norm := Y.eW_norm
  eW_lat := Y.eW_lat
  theta_tie := Y.theta_tie
  lam_tie := Y.lam_tie
  etaJ_tie := Y.etaJ_tie
  ty_inj := h
  isot_tie := Y.isot_eq_of_separated h
end RowsTieSum
namespace RowsTie
variable {R : RealDat D A Ks} {F : Face D A} {X0 : BaseLevelRowSide D} (Y : RowsTie R F X0)
theorem iSup_isot (i : Fin D.R.m) (π : D.what₂.FT) :
    (⨆ π', ⨆ (_ : Y.ty π' = Y.ty π), D.what₂.isot ((i : ℕ) + 1) π') = (R.Wp i (Y.ty π)).comap (Y.eW i) := by
  simp only [Y.ty_inj.eq_iff, iSup_iSup_eq_left, Y.isot_tie]
def toSum : RowsTieSum R F X0 where
  tup := Y.tup
  tup_inj := Y.tup_inj
  tup_zero := Y.tup_zero
  muAt_tie := Y.muAt_tie
  sharp := Y.sharp
  base := Y.base
  ty := Y.ty
  ft_tie := Y.ft_tie
  framedRowBaseTie := Y.framedRowBaseTie
  eV := Y.eV
  eV_range := Y.eV_range
  eV_norm := Y.eV_norm
  eV_rat := Y.eV_rat
  eV_lat := Y.eV_lat
  eMt_tie := Y.eMt_tie
  eW := Y.eW
  eW_range := Y.eW_range
  eW_norm := Y.eW_norm
  eW_lat := Y.eW_lat
  theta_tie := Y.theta_tie
  lam_tie := Y.lam_tie
  etaJ_tie := Y.etaJ_tie
  isot_sum := Y.iSup_isot
end RowsTie
end GlobalTheory.Mem
end


