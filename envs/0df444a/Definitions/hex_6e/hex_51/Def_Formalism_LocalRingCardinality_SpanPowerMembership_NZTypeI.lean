-- Prove2me | Definitions.hex_6e.hex_51.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeI
-- name    : Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeI
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T16:12:07.760458+00:00
-- url     : https://prove2.me/theorems/6e5187fc-3519-51b2-a735-560fc3e7a530
-- title:
--   NZType I
-- statement:
--   Definitions and structural lemmas for NZType I, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZTypeI.lean

import Definitions.hex_06.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeH
import Definitions.hex_e5.hex_49.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TwCore
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_77.hex_22.Thm_P2M_Formalism_BasicNotions_Examples__NZ_labelIdempotent_coeff_a7045ceed773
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
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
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
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
namespace Formalism.BasicNotions.Examples₂
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open scoped TensorProduct
theorem TwCore.charZeroK {R : Ranks} {H : Host R} {what₂ : Rows.Data R} [NumberField what₂.LL] [StarRing what₂.LL]
    {LL0 : IntermediateField ℚ what₂.LL} {N : NData R H what₂} (C : TwCore R H what₂ LL0 N) (i : C.Tw) :
    CharZero (FractionRing (C.O i)) := by
  have h1 : CharZero (FractionRing (C.O0 i)) := charZero_of_injective_ringHom (C.emb0 i).injective
  exact charZero_of_injective_ringHom
    (IsFractionRing.map (A := C.O0 i) (B := C.O i) (K := FractionRing (C.O0 i))
      (L := FractionRing (C.O i)) (C.O_inj i)).injective
namespace NZ
variable {R : Ranks} (H : Host R) (Lb : Lbl H) (what₂ : Rows.Data R) (h : NHyp H what₂)
  [NumberField what₂.LL] [StarRing what₂.LL] {LL0 : IntermediateField ℚ what₂.LL}
  (C : TwCore R H what₂ LL0 (ndG H Lb what₂ h))
instance : IsEmpty (ndG H Lb what₂ h).Loc := ⟨fun i => Empty.elim i⟩
def eAlgL (i : C.Tw) : MonoidAlgebra (FractionRing (C.O i)) (G0g (ndG H Lb what₂ h)) :=
  haveI := C.charZeroK i
  e0L H Lb what₂ h (FractionRing (C.O i))
theorem eAlgL_idem (i : C.Tw) : eAlgL H Lb what₂ h C i * eAlgL H Lb what₂ h C i = eAlgL H Lb what₂ h C i :=
  haveI := C.charZeroK i
  labelIdempotent_idem H Lb what₂ h _
theorem eAlgL_central (i : C.Tw) (x) : eAlgL H Lb what₂ h C i * x = x * eAlgL H Lb what₂ h C i :=
  haveI := C.charZeroK i
  labelIdempotent_central H Lb what₂ h _ x
theorem eAlgL_def (i : C.Tw) (b : Bool) (g) : (eAlgL H Lb what₂ h C i).coeff g =
    IsFractionRing.map (A := C.O0 i) (B := C.O i) (K := FractionRing (C.O0 i))
      (L := FractionRing (C.O i)) (C.O_inj i)
      ((if b then C.emb0 i else C.emb0b i) ((qcL H Lb what₂ h g : ℚ) : ↥LL0)) := by
  haveI := C.charZeroK i
  unfold eAlgL
  rw [labelIdempotent_coeff]
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true, map_ratCast]
set_option synthInstance.maxHeartbeats 400000 in

def toExpL : NExp R H what₂ LL0 (ndG H Lb what₂ h) C.toTw where
  Fm _ _ _ := PUnit
  actG _ _ _ := 1
  U := ⊥
  psiU _ _ := 1
  eAlg i _ := eAlgL H Lb what₂ h C i
  eLL0 g := ((qcL H Lb what₂ h g : ℚ) : ↥LL0)
  eAlg_def i b g := eAlgL_def H Lb what₂ h C i b g
  eAlg_idem i _ := eAlgL_idem H Lb what₂ h C i
  eAlg_central i _ x := eAlgL_central H Lb what₂ h C i x
  Bsup _ _ _ := ⊥
  Dat _ _ _ := Empty
  th _ _ _ d := d.elim
  lev _ _ _ d := d.elim
  thPsi _ _ _ _ _ _ d := d.elim
  thPsi_one _ _ _ _ d := d.elim
  thU _ _ _ _ _ d := d.elim
  twPsi _ _ _ _ _ := 0
  twPsi_one _ _ _ _ _ := Subsingleton.elim _ _
  twDel _ _ _ _ _ := 0
  delU _ _ _ := 1
  delU_unr := by intros; rfl
  delU_l := by intros; rfl
  delU_anti _ _ _ _ _ _ := by simp
  delU_open _ _ _ := by simp [MonoidHom.ker_one]
  delU_res := by intros; rfl
  delU_conj _ _ _ _ _ _ _ _ := ⟨1, fun _ => by simp⟩
  MtV _ _ _ _ _ _ := PUnit
  MtLat _ _ _ _ _ _ := ⊥
  MtLat_fg _ _ _ _ _ _ := Submodule.fg_bot
  MtLat_span _ _ _ _ _ _ := Subsingleton.elim _ _
  thP _ _ _ _ _ _ := 0
  hkF _ _ _ _ _ := 1
  embB _ _ _ := 0
  embB_inj _ _ _ _ _ _ := rfl
  eH _ _ _ := 1
  eH_idem _ _ _ := mul_one _
open Classical in
set_option synthInstance.maxHeartbeats 400000 in

def toThL : NTh R H what₂ LL0 (ndG H Lb what₂ h) C.toTw (toExpL H Lb what₂ h C) where
  iC := C.iC
  iC_int := C.iC_int
  aL i := if ∃ k, C.l i = H.g k then 1 else 0
  aL_g i k h := if_pos ⟨k, h⟩
  aL_off i h := if_neg fun ⟨k, hk⟩ => h k hk
  Pt _ _ := Empty
  ev _ _ _ := 0
  ev_smul _ _ _ _ _ y := y.elim
  ev_inj _ _ _ _ _ _ := rfl
  Lt _ _ := PUnit
  Let _ _ := Empty
  Harm _ _ := Set.univ
  Ctr _ _ := Empty
  ctrC _ _ κ := κ.elim
  Harm_def _ _ _ := ⟨fun _ κ => κ.elim, fun _ => trivial⟩
  thV _ _ _ _ y := y.elim
  thV_add _ _ _ _ _ y := y.elim
  thV_smul _ _ _ _ _ y := y.elim
  thV_addP _ _ _ _ _ y := y.elim
  thV_smulP _ _ _ _ _ y := y.elim
  datPhi _ _ _ d := d.elim
  datP _ _ _ d := d.elim
  recDet _ _ y := y.elim
  Kq _ _ _ := PUnit
  actK _ _ _ _ y := y
  actK_one _ _ _ _ := rfl
  actK_mul _ _ _ _ _ _ := rfl
  recDetq _ _ _ y := y.elim
  recDetq_mem _ _ _ y := y.elim
  recDet_act _ _ _ _ y := y.elim
  recDetq_act _ _ _ _ _ y := y.elim
  hkIdx _ _ _ _ := Empty
  hkMove _ _ _ _ c := c.elim
  hkU _ _ _ _ _ c := c.elim
  hk_ev _ _ _ _ _ _ _ _ _ _ y := y.elim
  MaximalUnramifiedExtension _ := ⊤
  FmUr _ _ _ := ⊤
  FmUr_smul := by intros; trivial
  FmUr_span _ _ _ := eq_top_iff.mpr fun x _ => (show x = 0 from rfl) ▸ Submodule.zero_mem _
  Bsup_def _ _ _ := le_antisymm bot_le fun x _ => (show x = 0 from rfl) ▸ Submodule.zero_mem _
end NZ
end Formalism.BasicNotions.Examples₂


