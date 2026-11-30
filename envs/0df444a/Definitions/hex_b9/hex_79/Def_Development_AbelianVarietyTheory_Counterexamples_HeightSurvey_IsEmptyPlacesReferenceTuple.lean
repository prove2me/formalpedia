-- Prove2me | Definitions.hex_b9.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_IsEmptyPlacesReferenceTuple
-- name    : Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_IsEmptyPlacesReferenceTuple
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T12:29:46.278118+00:00
-- url     : https://prove2.me/theorems/b9799c6f-0719-4d31-b020-eb27801e87ff
-- title:
--   Is Empty Places Reference Tuple
-- statement:
--   Definitions and structural lemmas for Is Empty Places Reference Tuple, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/IsEmptyPlacesReferenceTuple.lean

import Mathlib
import Definitions.hex_1d.hex_b6.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedMY
import Definitions.hex_8e.hex_bf.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeilUnr
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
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
namespace GlobalTheory.MeasTuple
theorem one_sub_pos {q : ℝ} (hq : 1 < q) {i : ℕ} (hi : 1 ≤ i) : 0 < 1 - q ^ (-(i : ℤ)) := by
  have : q ^ (-(i : ℤ)) < 1 := zpow_lt_one_of_neg₀ hq (by omega)
  linarith
theorem prod_pos' {q : ℝ} (hq : 1 < q) (n : ℕ) : 0 < ∏ i ∈ Finset.Icc 1 n, (1 - q ^ (-(i : ℤ))) :=
  Finset.prod_pos fun _ hi => one_sub_pos hq (Finset.mem_Icc.1 hi).1
theorem parIdx_pos {q : ℝ} (hq : 1 < q) (r s : ℕ) : 0 < parIdx q r s := by
  unfold parIdx
  have := prod_pos' hq (r + s); have := prod_pos' hq r; have := prod_pos' hq s
  have : 0 < q := by linarith
  positivity
theorem parIdx_zero {q : ℝ} (hq : 1 < q) (r : ℕ) : parIdx q r 0 = 1 := by
  unfold parIdx
  have := (prod_pos' hq r).ne'
  simp only [mul_zero, pow_zero, add_zero, one_mul]
  rw [show Finset.Icc 1 0 = (∅ : Finset ℕ) from rfl, Finset.prod_empty, mul_one, div_self this]
variable {D : D7}
theorem isEmpty_places_reference_tuple (Z : DivX D) : IsEmpty (Z.QPl D.what₂.mu0) := by
  refine ⟨fun v => ?_⟩
  obtain ⟨p, hp, -⟩ := Z.qv_char _ (Or.inl rfl) v
  rw [Z.degreeZero_partial_set_empty] at hp
  simp at hp
def setMY (X : ThetaX D) (Z : DivX D) : ThetaX D :=
  { X with
    mY := fun μ j => ∏ v : Z.QPl μ, parIdx (Z.qv μ v) D.R.r (j * D.R.t)
    mY_pos := fun μ j => Finset.prod_pos fun v _ => parIdx_pos (by exact_mod_cast Z.qv_gt μ v) _ _
    adelicDataRowMeasureScale_trivialTuple := fun j => by
      haveI := isEmpty_places_reference_tuple Z
      exact Fintype.prod_empty _
    mY_zero := fun μ => Finset.prod_eq_one fun v _ => by
      rw [zero_mul]; exact parIdx_zero (by exact_mod_cast Z.qv_gt μ v) _ }
def thetaDivisorRestriction {X : ThetaX D} (T : ThetaTied D X) (Z : DivX D) : ThetaTied D (setMY X Z) :=
  { T with }
def rep (Z : DivX D) (n : ℕ) : DivX D :=
  { Z with
    QPl := fun μ => Fin n × Z.QPl μ
    finQ := fun _ => inferInstance
    qv := fun μ v => Z.qv μ v.2
    qv_gt := fun μ v => Z.qv_gt μ v.2
    qv_char := fun μ h v => Z.qv_char μ h v.2
    nu := fun μ v => Z.nu μ v.2
    nu_ne := fun μ v => Z.nu_ne μ v.2
    nu_abs := fun μ v => Z.nu_abs μ v.2
    ZQ := fun μ v => Z.ZQ μ v.2
    quotientLocalValueFirst := fun μ v => Z.quotientLocalValueFirst μ v.2
    typeDim := fun μ v => Z.typeDim μ v.2 }
open IsDedekindDomain NumberField in

def PlacesTied {X : ThetaX D} (T : ThetaTied D X) (Z : DivX D) : Prop :=
  ∀ μ, ∃ e : Z.QPl μ ↪ HeightOneSpectrum (𝓞 D.host.F), (∀ v, Z.qv μ v = Ideal.absNorm (e v).asIdeal) ∧
    ∀ S, UnramOutside D (T.eChr (X.chrOf μ 1 * (X.chrOf D.what₂.mu0 1)⁻¹)) S ↔ ∀ v, e v ∈ S
end GlobalTheory.MeasTuple
end


