-- Prove2me | Definitions.hex_d7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGrpDataMapHaar
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGrpDataMapHaar
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T15:01:39.338833+00:00
-- url     : https://prove2.me/theorems/d744e325-2589-58fd-b14e-f8820d96fb12
-- title:
--   Exists Grp Data Map Haar
-- statement:
--   Definitions and structural lemmas for Exists Grp Data Map Haar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsGrpDataMapHaar.lean

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_a4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotTrivialAndTwist
import Definitions.hex_ae.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_BlockOrderedSquareIntegrable
import Definitions.hex_ae.hex_59.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqEqOfOmegaDensity
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7d.hex_ca.Thm_GlobalTheory_RealPar_BlockOrd_cov_mem
import Theorems.hex_92.hex_b8.Thm_GlobalTheory_RealPar_KStabLie_Jm_sq
import Theorems.hex_59.hex_6f.Thm_GlobalTheory_RealPar_KStabLie_smul_mem_upq
import Theorems.hex_ef.hex_7d.Thm_GlobalTheory_RealPar_mem_Upq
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta MeasureTheory Matrix
open scoped NNReal
noncomputable section
namespace GlobalTheory.DetSqrtCover
variable {p q : ℕ}
theorem exp_add_smul (X : Mat p q) (s t : ℝ) :
    NormedSpace.exp ((s + t) • X) = NormedSpace.exp (s • X) * NormedSpace.exp (t • X) := by
  rw [add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl X).smul_left s).smul_right t)
theorem det_exp (X : Mat p q) : (NormedSpace.exp X).det = Complex.exp X.trace := by
  set f : ℝ → ℂ := fun t => (NormedSpace.exp (t • X)).det with hf
  have hd : ∀ t, HasDerivAt f (f t * X.trace) t := by
    intro t
    have h0 : HasDerivAt f X.trace (t - t) := by
      rw [sub_self]; exact GlobalTheory.RealPar.Cover.hasDerivAt_det_exp X
    have h1 := (h0.comp_sub_const t t).const_mul (f t)
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    simp only [hf]
    rw [← Matrix.det_mul, ← exp_add_smul, add_sub_cancel]
  have hg : ∀ t : ℝ, HasDerivAt (fun s : ℝ => f s * Complex.exp (-(s * X.trace))) 0 t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => -((s : ℂ) * X.trace)) (-X.trace) t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const X.trace).fun_neg
    exact ((hd t).fun_mul h1.cexp).congr_deriv (by ring)
  have h2 := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt) (fun t => (hg t).deriv) 1 0
  simp only [hf, one_smul, zero_smul, NormedSpace.exp_zero, Matrix.det_one, Complex.ofReal_one, one_mul,
    Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, Complex.exp_neg] at h2
  exact (mul_inv_eq_one₀ (Complex.exp_ne_zero _)).1 h2
theorem exp_mul_exp_neg (X : Mat p q) : NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_right, add_neg_cancel, NormedSpace.exp_zero]
theorem exp_neg_mul_exp (X : Mat p q) : NormedSpace.exp (-X) * NormedSpace.exp X = 1 := by
  simpa using exp_mul_exp_neg (-X)
def expGL (X : Mat p q) : GL (Ix p q) ℂ :=
  ⟨NormedSpace.exp X, NormedSpace.exp (-X), exp_mul_exp_neg X, exp_neg_mul_exp X⟩
theorem continuous_mexp : Continuous fun X : Mat p q => NormedSpace.exp X := by
  open scoped Matrix.Norms.Operator in
  exact NormedSpace.exp_continuous
theorem continuous_expGL : Continuous (expGL : Mat p q → GL (Ix p q) ℂ) :=
  Units.continuous_iff.2 ⟨continuous_mexp, continuous_mexp.comp continuous_neg⟩
theorem expGL_mem {X : Mat p q} (hX : X ∈ upq p q) : expGL X ∈ Formalism.UG.Upq p q := by
  have hJ : Jm p q * Jm p q = 1 := GlobalTheory.RealPar.KStabLie.Jm_sq p q
  let U : (Mat p q)ˣ := ⟨Jm p q, Jm p q, hJ, hJ⟩
  have h1 : Xᴴ = U.val * (-X) * U⁻¹.val := by
    change Xᴴ = Jm p q * (-X) * Jm p q
    have h : Xᴴ * Jm p q = Jm p q * (-X) := by
      rw [Matrix.mul_neg]; exact eq_neg_of_add_eq_zero_left hX
    rw [← h, Matrix.mul_assoc, hJ, Matrix.mul_one]
  have h2 : (NormedSpace.exp X)ᴴ = Jm p q * NormedSpace.exp (-X) * Jm p q := by
    rw [← Matrix.exp_conjTranspose, h1, Matrix.exp_units_conj]
    rfl
  rw [GlobalTheory.RealPar.mem_Upq]
  change (NormedSpace.exp X)ᴴ * Jm p q * NormedSpace.exp X = Jm p q
  rw [h2, Matrix.mul_assoc _ (Jm p q) (Jm p q), hJ, Matrix.mul_one, Matrix.mul_assoc, exp_neg_mul_exp, Matrix.mul_one]
def expHalf (X : Mat p q) : ℂˣ := Units.mk0 (Complex.exp (X.trace / 2)) (Complex.exp_ne_zero _)
theorem continuous_expHalf : Continuous (expHalf : Mat p q → ℂˣ) :=
  Units.isEmbedding_val₀.continuous_iff.2
    (Complex.continuous_exp.comp (continuous_id.matrix_trace.div_const 2))
theorem expHalf_sq (X : Mat p q) : ((expHalf X : ℂˣ) : ℂ) ^ 2 = (NormedSpace.exp X).det := by
  rw [det_exp, expHalf, Units.val_mk0, sq, ← Complex.exp_add, add_halves]
def cover (p q : ℕ) : Subgroup (GL (Ix p q) ℂ × ℂˣ) where
  carrier := {z | z.1 ∈ Formalism.UG.Upq p q ∧ (z.2 : ℂ) ^ 2 = (z.1 : Mat p q).det}
  one_mem' := ⟨one_mem _, by simp⟩
  mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by
    simp only [Prod.snd_mul, Prod.fst_mul, Units.val_mul, Matrix.det_mul, mul_pow, ha.2, hb.2]⟩
  inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by
    simp only [Prod.snd_inv, Prod.fst_inv, Units.val_inv_eq_inv_val, inv_pow, ha.2, Matrix.coe_units_inv,
      Matrix.det_nonsing_inv, Ring.inverse_eq_inv']⟩
theorem isClosed_cover : IsClosed (cover p q : Set (GL (Ix p q) ℂ × ℂˣ)) := by
  have c1 : Continuous fun z : GL (Ix p q) ℂ × ℂˣ => (z.1 : Mat p q) := Units.continuous_val.comp continuous_fst
  have c2 : Continuous fun z : GL (Ix p q) ℂ × ℂˣ => (z.2 : ℂ) := Units.continuous_val.comp continuous_snd
  exact (isClosed_eq ((c1.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul c1)
    (continuous_const (y := Jm p q))).inter (isClosed_eq (c2.pow 2) c1.matrix_det)
instance locallyCompact_cover : LocallyCompactSpace (cover p q) := by
  haveI : LocallyCompactSpace (Mat p q) := inferInstanceAs (LocallyCompactSpace (Ix p q → Ix p q → ℂ))
  haveI : LocallyCompactSpace (Mat p q)ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.isClosedEmbedding.locallyCompactSpace
  haveI : LocallyCompactSpace (GL (Ix p q) ℂ) := Units.isClosedEmbedding_embedProduct.locallyCompactSpace
  haveI : LocallyCompactSpace ℂᵐᵒᵖ := MulOpposite.opHomeomorph.symm.isClosedEmbedding.locallyCompactSpace
  haveI : LocallyCompactSpace ℂˣ := Units.isClosedEmbedding_embedProduct.locallyCompactSpace
  exact isClosed_cover.locallyCompactSpace
instance measurable_cover : MeasurableSpace (cover p q) := borel _
instance borel_cover : BorelSpace (cover p q) := ⟨rfl⟩
open Classical in

def expLift (X : Mat p q) : cover p q :=
  if h : X ∈ upq p q then ⟨(expGL X, expHalf X), expGL_mem h, expHalf_sq X⟩ else 1
theorem expLift_val {X : Mat p q} (h : X ∈ upq p q) : (expLift X).1 = (expGL X, expHalf X) := by
  rw [expLift, dif_pos h]
def grpOf (p q : ℕ) (ν : Measure (cover p q)) [ν.IsHaarMeasure] : GrpData p q where
  G := cover p q
  haar := ν
  cov := (MonoidHom.fst _ _).comp (cover p q).subtype
  sq := (MonoidHom.snd _ _).comp (cover p q).subtype
  cov_mem x := x.2.1
  sq_sq x := x.2.2
  bij g hg w hw := ⟨⟨(g, w), hg, hw⟩, ⟨rfl, rfl⟩, fun _ hy => Subtype.ext (Prod.ext hy.1 hy.2)⟩
  emb := Topology.IsEmbedding.subtypeVal
  expt := expLift
  expt_cov X hX := by
    change ((expLift X).1.1 : Mat p q) = _
    rw [expLift_val hX]; rfl
  expt_cont := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact (continuous_expGL.prodMk continuous_expHalf).continuousOn.congr fun X hX => expLift_val hX
  expt_zero := by
    apply Subtype.ext
    rw [expLift_val (by simp [upq])]
    refine Prod.ext (Units.ext ?_) (Units.ext ?_)
    · exact NormedSpace.exp_zero
    · simp [expHalf]
  expt_add X hX s t := by
    apply Subtype.ext
    have h := GlobalTheory.RealPar.KStabLie.smul_mem_upq hX
    rw [Subgroup.coe_mul, expLift_val (h _), expLift_val (h _), expLift_val (h _)]
    refine Prod.ext (Units.ext ?_) (Units.ext ?_)
    · exact exp_add_smul X s t
    · simp [expHalf, add_smul, add_div, Complex.exp_add]
def covHom (T : GrpData p q) : T.G →* UpqT p q :=
  (T.cov.codRestrict (Formalism.UG.Upq p q) T.cov_mem : T.G →* Formalism.UG.Upq p q)
end GlobalTheory.DetSqrtCover
end


