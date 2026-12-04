-- Prove2me | Definitions.hex_9a.hex_36.Def_Formalism_LocalRingCardinality_SpanPowerMembership_EmbeddingBaseFieldCondition
-- name    : Formalism_LocalRingCardinality_SpanPowerMembership_EmbeddingBaseFieldCondition
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T17:43:47.239859+00:00
-- url     : https://prove2.me/theorems/9a362648-932b-5e9d-b056-f56a8eefd756
-- title:
--   Embedding Base Field Condition
-- statement:
--   Definitions and structural lemmas for Embedding Base Field Condition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/EmbeddingBaseFieldCondition.lean

import Definitions.hex_90.hex_9f.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RangeInclEqSpan
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_42.hex_a8.Def_Formalism_SharpRestriction_InertJacobiLevels_ResCharConj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c6.hex_8a.Thm_P2M_Formalism_BasicNotions_Examples__NZ_basis_of_basisF_47497a22e0ae
import Theorems.hex_33.hex_d9.Thm_P2M_Formalism_BasicNotions_Examples__TwCore_range_incl_eq_span_5e22c86bb6e1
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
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
namespace Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.Inhab
open scoped TensorProduct
section Coord
variable {K F W ι : Type} [Field K] [Field F] [AddCommGroup W] [Module K W] [Fintype ι] [DecidableEq ι]
  (σ : K →+* F) (b : Module.Basis ι K W)
def coordMap : W →ₛₗ[σ] (ι → F) where
  toFun x a := σ (b.repr x a)
  map_add' x y := funext fun a => by simp
  map_smul' c x := funext fun a => by simp
theorem coordMap_apply (x : W) (a : ι) : coordMap σ b x a = σ (b.repr x a) := rfl
theorem coordMap_basis (i : ι) : coordMap σ b (b i) = Pi.single i 1 := by
  funext a
  rw [coordMap_apply, b.repr_self, Finsupp.single_apply, Pi.single_apply]
  split_ifs with h1 h2 h2
  · exact map_one σ
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · exact map_zero σ
theorem coordMap_good : LinearIndependent F (fun i => coordMap σ b (b i)) ∧
    Submodule.span F (Set.range fun i => coordMap σ b (b i)) = ⊤ := by
  have e : (fun i => coordMap σ b (b i)) = ⇑(Pi.basisFun F ι) :=
    funext fun i => (coordMap_basis σ b i).trans (Pi.basisFun_apply _ _ i).symm
  rw [e]
  exact ⟨(Pi.basisFun F ι).linearIndependent, (Pi.basisFun F ι).span_eq⟩
theorem coordMap_image_range : coordMap σ b '' Set.range b = Set.range fun a : ι => (Pi.single a 1 : ι → F) := by
  rw [← Set.range_comp]
  exact congrArg Set.range (funext fun i => coordMap_basis σ b i)
end Coord
variable (D : D7) [hL : IsEmpty D.nd.Loc] (C : TwCore D.R D.host D.what₂ D.LL0 D.nd) (I : NzIn C)
  (he : ∀ g : G0g D.nd, D.what₂.embLL ((I.eL g : ↥D.LL0) : D.what₂.LL) = D.ntypes.e0.coeff g)
def gapN : TwGap D where
  ntw := C.toTwN I
  nexp := C.toExpN I
  nth := C.toThN I
  ntwbr := C.br
  ntwbr_ind := C.br_ind
  nStage_trivialCharacter_coeff_eq := he
  cover := C.cover
abbrev recN : D7 := withTw D (gapN D C I he)
set_option synthInstance.maxHeartbeats 400000 in

structure EmbC where
  twI : D.what₂.places.Pl → C.Tw
  twI_l : ∀ w, C.l (twI w) = D.what₂.places.resChar w
  embW : ∀ w, D.what₂.LL →+* FractionRing (C.Ok (twI w) 1)
  embW_w : ∀ w (x : D.what₂.LL), 0 ≤ D.what₂.places.val w x ↔
    embW w x ∈ (algebraMap (C.Ok (twI w) 1) (FractionRing (C.Ok (twI w) 1))).range
  embedding_baseField_condition : ∀ w (x : D.LL0) (y z : C.O0 (twI w)), z ≠ 0 →
    C.emb0 (twI w) x * algebraMap (C.O0 (twI w)) (FractionRing (C.O0 (twI w))) z =
      algebraMap (C.O0 (twI w)) (FractionRing (C.O0 (twI w))) y →
    embW w (x : D.what₂.LL) * algebraMap (C.Ok (twI w) 1) (FractionRing (C.Ok (twI w) 1))
        (algebraMap (C.O (twI w)) (C.Ok (twI w) 1) (algebraMap (C.O0 (twI w)) (C.O (twI w)) z)) =
      algebraMap (C.Ok (twI w) 1) (FractionRing (C.Ok (twI w) 1))
        (algebraMap (C.O (twI w)) (C.Ok (twI w) 1) (algebraMap (C.O0 (twI w)) (C.O (twI w)) y))
variable (E : EmbC D C)
structure StdMt where
  bT : ∀ w j, Module.Basis (I.ixM j) D.what₂.LL (D.what₂.MtL (D.what₂.muTw w) j)
  bT_gen : ∀ w j, {x | D.what₂.jMt (D.what₂.muTw w) j x ∈ (D.what₂.MtLat (D.what₂.muTw w) j).gen} = Set.range (bT w j)
variable (S : StdMt D C I)
def eMtN (w : D.what₂.places.Pl) (j : ℕ) :
    D.what₂.MtL (D.what₂.muTw w) j →ₛₗ[E.embW w] (I.ixM j → FractionRing (C.Ok (E.twI w) 1)) :=
  coordMap (E.embW w) (S.bT w j)
theorem eMtN_basis (w : D.what₂.places.Pl) (j : ℕ)
    (b : Module.Basis (Module.Free.ChooseBasisIndex D.what₂.LL (D.what₂.MtL (D.what₂.muTw w) j))
      D.what₂.LL (D.what₂.MtL (D.what₂.muTw w) j)) :
    LinearIndependent (FractionRing (C.Ok (E.twI w) 1)) (fun i => eMtN D C I E S w j (b i)) ∧
      Submodule.span (FractionRing (C.Ok (E.twI w) 1)) (Set.range fun i => eMtN D C I E S w j (b i)) = ⊤ :=
  haveI : Module.Finite D.what₂.LL (D.what₂.MtL (D.what₂.muTw w) j) := Module.Finite.of_basis (S.bT w j)
  haveI : Finite (Module.Free.ChooseBasisIndex D.what₂.LL (D.what₂.MtL (D.what₂.muTw w) j)) :=
    Module.Finite.finite_basis b
  letI : Fintype (Module.Free.ChooseBasisIndex D.what₂.LL (D.what₂.MtL (D.what₂.muTw w) j)) := Fintype.ofFinite _
  basis_of_basisF (E.embW w) (coordMap (E.embW w) (S.bT w j)) (S.bT w j)
    (coordMap_good (E.embW w) (S.bT w j)) b
theorem eMtN_lat (w : D.what₂.places.Pl) (j : ℕ) :
    Submodule.span (C.Ok (E.twI w) 1)
      (eMtN D C I E S w j '' {x | D.what₂.jMt (D.what₂.muTw w) j x ∈ (D.what₂.MtLat (D.what₂.muTw w) j).gen}) =
    LinearMap.range (TwCore.incl (C.Ok (E.twI w) 1) (FractionRing (C.Ok (E.twI w) 1)) (I.ixM j)) := by
  rw [S.bT_gen w j, TwCore.range_incl_eq_span]
  exact congrArg _ (coordMap_image_range (E.embW w) (S.bT w j))
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in

def nchN : NChoice (recN D C I he) :=
  NChoice.ofOk (recN D C I he) E.twI E.twI_l (fun _ => true) (fun _ => ∅) (fun _ => 1) (fun _ => 1) E.embW E.embW_w
    (eMtN D C I E S) (fun w j _ _ _ => eMtN_basis D C I E S w j) (fun w j _ _ _ => eMtN_lat D C I E S w j)
end Formalism.BasicNotions.Examples₂.NZ


