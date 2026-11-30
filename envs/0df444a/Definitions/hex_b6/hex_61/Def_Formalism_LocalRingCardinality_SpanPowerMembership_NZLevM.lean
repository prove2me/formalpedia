-- Prove2me | Definitions.hex_b6.hex_61.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevM
-- name    : Formalism_LocalRingCardinality_SpanPowerMembership_NZLevM
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-30T16:51:45.889102+00:00
-- url     : https://prove2.me/theorems/b661f2cb-7d07-5643-bb70-bcc70fa0b807
-- title:
--   NZLev M
-- statement:
--   Definitions and structural lemmas for NZLev M, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevM.lean

import Definitions.hex_3a.hex_f8.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevL
import Definitions.hex_e6.hex_22.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColA
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_07.hex_9a.Thm_P2M_Formalism_BasicNotions_Examples__LevelValuationRings_hidaSettingOfEven_6fc5b055357a
import Theorems.hex_ab.hex_df.Thm_P2M_Formalism_BasicNotions_Examples__NZ_Fb_li_e8ab3baa2e7c
import Theorems.hex_d4.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__NZ_M_eq_fe7f6db0c9eb
import Theorems.hex_27.hex_a1.Thm_P2M_Formalism_BasicNotions_Examples__NZ_charZero_of_setting_1eaa1a24f3d2
import Theorems.hex_c7.hex_8d.Thm_P2M_Formalism_BasicNotions_Examples__NZ_gatC_d_2e7f63333828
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
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.homRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.prodRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restrictRepresentation_coe
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restricted_operator_coe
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
namespace Formalism.BasicNotions.Examples₂.NZ
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.LevelValuationRings Formalism.MainNotions.G Formalism.FrobeniusOrbits NumberField Formalism.MainNotions.Inhab
section One
variable {R : Ranks} {H : Host R} {p : ℕ}
theorem charZero_Kn (S : Served H p) :
    haveI : Fact p.Prime := ⟨S.prime⟩
    CharZero (Kn p (orderOf (gPsi S))) :=
  haveI : Fact p.Prime := ⟨S.prime⟩
  charZero_of_setting (hidaSettingOfEven p _ S.five_le (ord_spec S).2.1 (ord_spec S).2.2)
theorem p_ne_Kn (S : Served H p) :
    haveI : Fact p.Prime := ⟨S.prime⟩
    ((p : ℕ) : Kn p (orderOf (gPsi S))) ≠ 0 :=
  haveI : Fact p.Prime := ⟨S.prime⟩
  haveI := charZero_Kn S
  Nat.cast_ne_zero.mpr S.prime.ne_zero
theorem nOrb_pos (S : Served H p) : 0 < nOrb S := Nat.card_pos
def gatNZ (S : Served H p) (T : Set ↥(R.Psi)) (r : ℕ) (lam : ↥(R.Psi) → DomWeight (R.N 0))
    (comp : Type) [Fintype comp] (e : ℕ) : GAtP p :=
  haveI : Fact p.Prime := ⟨S.prime⟩
  haveI := charZero_Kn S
  { O := On p (orderOf (gPsi S))
    Kf := Kn p (orderOf (gPsi S))
    P := placesOf S T r lam
    comp := comp
    lev := fun _ => levB (placesOf S T r lam) (p_ne_Kn S)
    e := e }
theorem gatNZ_d (S : Served H p) (T : Set ↥(R.Psi)) (r : ℕ) (lam : ↥(R.Psi) → DomWeight (R.N 0))
    (comp : Type) [Fintype comp] [DecidableEq comp] (e : ℕ) : (gatNZ S T r lam comp e).d = Fintype.card comp := by
  haveI : Fact p.Prime := ⟨S.prime⟩
  haveI := charZero_Kn S
  exact gatC_d (placesOf S T r lam) (p_ne_Kn S) comp ⟨0, nOrb_pos S⟩
def FbNZ (S : Served H p) (T : Set ↥(R.Psi)) (r : ℕ) (lam : ↥(R.Psi) → DomWeight (R.N 0))
    (comp : Type) [Fintype comp] [DecidableEq comp] (e : ℕ) (c : comp) : (gatNZ S T r lam comp e).Fn :=
  haveI : Fact p.Prime := ⟨S.prime⟩
  haveI := charZero_Kn S
  Fb (placesOf S T r lam) (p_ne_Kn S) comp c
theorem FbNZ_li (S : Served H p) (T : Set ↥(R.Psi)) (r : ℕ) (lam : ↥(R.Psi) → DomWeight (R.N 0))
    (comp : Type) [Fintype comp] [DecidableEq comp] (e : ℕ) :
    LinearIndependent (gatNZ S T r lam comp e).Kf (FbNZ S T r lam comp e) := by
  haveI : Fact p.Prime := ⟨S.prime⟩
  haveI := charZero_Kn S
  exact Fb_li (placesOf S T r lam) (p_ne_Kn S) comp ⟨0, nOrb_pos S⟩
theorem FbNZ_span (S : Served H p) (T : Set ↥(R.Psi)) (r : ℕ) (lam : ↥(R.Psi) → DomWeight (R.N 0))
    (comp : Type) [Fintype comp] [DecidableEq comp] (e : ℕ) :
    Submodule.span (gatNZ S T r lam comp e).O (Set.range (FbNZ S T r lam comp e)) = (gatNZ S T r lam comp e).M := by
  haveI : Fact p.Prime := ⟨S.prime⟩
  haveI := charZero_Kn S
  exact M_eq (placesOf S T r lam) (p_ne_Kn S) comp ⟨0, nOrb_pos S⟩
end One
open Classical in

def withGatNZ (D : D7) (h1 : ∀ u, Module.finrank ℂ (D.mem u).A.Mu0 = Fintype.card ((D.mem u).C.cls 0))
    (rOf : D.what₂.Word → ℕ → ℕ) (eOf : ℕ → ℕ) (bs : D.what₂.Word → ℕ → Set ↥(D.R.Psi)) : D7 :=
  { D with
    gat := fun u w h => gatNZ (served_of h) (bs u (D.what₂.places.resChar w))
      (rOf u (D.what₂.places.resChar w)) (fun ψ => (D.fm u).lam 0 (D.eTau.symm ψ)) ((D.mem u).C.cls 0)
      (eOf (D.what₂.places.resChar w))
    gat_d := fun u _ _ => (gatNZ_d _ _ _ _ _ _).trans (h1 u).symm }
variable (D : D7) (h1 : ∀ u, Module.finrank ℂ (D.mem u).A.Mu0 = Fintype.card ((D.mem u).C.cls 0))
  (rOf : D.what₂.Word → ℕ → ℕ) (eOf : ℕ → ℕ) (bs : D.what₂.Word → ℕ → Set ↥(D.R.Psi))
def gatTiesNZ : GatTies (withGatNZ D h1 rOf eOf bs) where
  gat_k := fun _ _ _ => k_pos D.R
  gat_n := fun _ _ h _ P hP hL σ hσ => @orderOf_frobenius_image_eq _ D.host _ (served_of h) P hP hL σ hσ
  gat_pos := fun u w h => (posPsi (served_of h) (bs u (D.what₂.places.resChar w))).trans D.eTau.symm
  gat_step := fun u w h v s P hP hL σ hσ =>
    @position_succ_eq_mul_frobenius _ D.host _ (served_of h) (bs u (D.what₂.places.resChar w)) _ D.eTau v s P hP hL σ hσ
  gat_lam := fun _ _ _ _ _ _ => rfl
open Classical in

def gatBasisNZ
    (eι : ∀ u, ((D.fm u).lat 0).ι ≃ (D.mem u).C.cls 0)
    (embW : ∀ u (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)),
      D.what₂.LL →+* ((withGatNZ D h1 rOf eOf bs).gat u w hg).Kf)
    (embW_int : ∀ u w hg (x : D.what₂.LL), (0 : WithTop ℤ) ≤ D.what₂.places.val w x ↔
      embW u w hg x ∈ Set.range (algebraMap ((withGatNZ D h1 rOf eOf bs).gat u w hg).O
        ((withGatNZ D h1 rOf eOf bs).gat u w hg).Kf)) :
    GatBasis (withGatNZ D h1 rOf eOf bs) where
  embW := embW
  embW_int := embW_int
  bas u w hg a := FbNZ (served_of hg) _ _ _ ((D.mem u).C.cls 0) _ (eι u a)
  bas_li u w hg := (FbNZ_li (served_of hg) _ _ _ ((D.mem u).C.cls 0) _).comp _ (eι u).injective
  bas_span u w hg := by
    refine Eq.trans ?_ (FbNZ_span (served_of hg) _ _ _ ((D.mem u).C.cls 0) _)
    congr 1
    ext x; constructor
    · rintro ⟨a, rfl⟩; exact ⟨eι u a, rfl⟩
    · rintro ⟨c, rfl⟩
      refine ⟨(eι u).symm c, ?_⟩
      simp only [Equiv.apply_symm_apply]
      congr
end Formalism.BasicNotions.Examples₂.NZ


