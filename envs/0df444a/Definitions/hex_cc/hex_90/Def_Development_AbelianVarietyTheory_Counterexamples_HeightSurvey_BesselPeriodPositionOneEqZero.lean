-- Prove2me | Definitions.hex_cc.hex_90.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_BesselPeriodPositionOneEqZero
-- name    : Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_BesselPeriodPositionOneEqZero
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T15:03:34.988058+00:00
-- url     : https://prove2.me/theorems/cc90fe13-1a15-52bf-a43d-33bf335f65ca
-- title:
--   Bessel Period Position One Eq Zero
-- statement:
--   Definitions and structural lemmas for Bessel Period Position One Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/BesselPeriodPositionOneEqZero.lean

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
namespace GlobalTheory.BesselGap
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
abbrev Tri (D : D7) : Type 1 := (A : HSp D) × (B : HSp D) × (A.V →ₗ[D.host.E] B.V)
def tri0 (D : D7) : Tri D := ⟨D.sp.X 0, D.sp.Y 0, D.sp.iXY 0⟩
def Pos' (X : ThetaX D) (A B : HSp D) (ι : A.V →ₗ[D.host.E] B.V) : Type :=
  {_q : X.Pos (D.sp.X 0) (D.sp.Y 0) (D.sp.iXY 0) × Bool // (⟨A, B, ι⟩ : Tri D) = tri0 D}
def where₂ (X : ThetaX D) {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V} (q : Pos' X A B ι) : X.Pos A B ι :=
  cast (congrArg (fun τ : Tri D => X.Pos τ.1 τ.2.1 τ.2.2) q.2.symm) q.1.1
open Classical in

def emb (X : ThetaX D) (t j : ℕ) : (X.Xs t j).V →ₗ[D.host.E] (X.Ys t j).V :=
  if (⟨X.Xs t j, X.Ys t j, X.iXYs t j⟩ : Tri D) = tri0 D then -X.iXYs t j else X.iXYs t j
theorem emb_isom (X : ThetaX D) (t j : ℕ) (hj : j < D.R.m) : HSpace.IsIsomEmb (X.Xs t j) (X.Ys t j) (emb X t j) := by
  intro x y
  unfold emb
  split_ifs
  · simpa using X.iXYs_isom t j hj x y
  · exact X.iXYs_isom t j hj x y
def cut (X : ThetaX D) : ThetaX D :=
  { X with
    iXYs := emb X
    iXYs_isom := emb_isom X
    Pos := Pos' X
    Bper := fun A B ι q s φ F => if q.1.2 then X.Bper A B ι (where₂ X q) s φ F else 0
    Bper_right := fun A B ι q s φ => by
      cases h : q.1.2
      · exact ⟨by simp, by simp⟩
      · simpa using X.Bper_right A B ι (where₂ X q) s φ
    Bper_add_left := fun A B ι q s φ φ' F => by
      split_ifs
      · exact X.Bper_add_left ..
      · simp
    Bper_smul_left := fun A B ι q s c φ F => by
      split_ifs
      · exact X.Bper_smul_left ..
      · simp
    Bper_odd := fun A B ι q ho s s' φ F => by
      split_ifs
      · exact X.Bper_odd _ _ _ _ ho ..
      · rfl
    pos1 := fun u => ⟨(X.pos1 u, false), rfl⟩
    posSym := fun u => ⟨(X.posSym u, true), rfl⟩ }
def cutT {X : ThetaX D} (T : ThetaTied D X) : ThetaTied D (cut X) := { T with }
def cutW {X : ThetaX D} {T : ThetaTied D X} (W : WeilTied D X T) : WeilTied D (cut X) (cutT T) :=
  { W with om_tw := ⟨W.om_tw.1, W.om_tw.2, W.om_tw.3, W.om_tw.4⟩ }
def cutB {X : ThetaX D} {T : ThetaTied D X} {W : WeilTied D X T} (B : BesselTied D X T W) :
    BesselTied D (cut X) (cutT T) (cutW W) where
  dat A B' ι ho q := B.dat A B' ι ho (where₂ X q)
  dat_y A B' ι ho q := B.dat_y A B' ι ho (where₂ X q)
  besC A B' ι q := B.besC A B' ι (where₂ X q)
  besC_pos A B' ι q := B.besC_pos A B' ι (where₂ X q)
  besC_one A B' ι q := B.besC_one A B' ι (where₂ X q)
  bper A B' ι ho hr hs hi q hq sF μ 𝓕 hv μN 𝓕N h1 h2 h3 s hs' φ F hφ := by
    obtain ⟨u, hu⟩ := hq
    have hq : q.1 = (X.posSym u, true) :=
      (Subtype.heq_iff_coe_eq (fun _ => iff_of_true q.2 rfl)).1 hu
    have h4 : HEq (where₂ X q) (X.posSym u) := (cast_heq _ _).trans (heq_of_eq (congrArg Prod.fst hq))
    have h5 : q.1.2 = true := congrArg Prod.snd hq
    have := B.bper A B' ι ho hr hs hi (where₂ X q) ⟨u, h4⟩ sF μ 𝓕 hv μN 𝓕N h1 h2 h3 s hs' φ F hφ
    show (if q.1.2 then X.Bper A B' ι (where₂ X q) sF φ F else 0) = _
    rw [if_pos h5]
    exact this
def cutAll {X : ThetaX D} {Ap : TH.ProvA} (H : AllTied D X Ap) : AllTied D (cut X) Ap where
  T := cutT H.T
  sm := H.sm
  ty := H.ty
  W := cutW H.W
  unr := H.unr
  kf := { H.kf with }
  phiUp := H.phiUp
  B := cutB H.B
  real := H.real
  prov := H.prov
end GlobalTheory.BesselGap
end


