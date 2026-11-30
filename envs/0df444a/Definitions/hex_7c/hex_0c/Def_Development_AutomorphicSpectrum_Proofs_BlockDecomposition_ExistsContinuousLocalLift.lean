-- Prove2me | Definitions.hex_7c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsContinuousLocalLift
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsContinuousLocalLift
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T14:52:55.131321+00:00
-- url     : https://prove2.me/theorems/7c0c6819-793a-5918-a435-3cd437375415
-- title:
--   Exists Continuous Local Lift
-- statement:
--   Definitions and structural lemmas for Exists Continuous Local Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsContinuousLocalLift.lean

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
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
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
namespace GlobalTheory.CompanionTheory.SaGen.ExLift
section Ring
variable {R S : Type} [CommRing R] [CommRing S] {M : ℕ}
def liftM (i : R →+ S) (X : Matrix (Fin M) (Fin M) R) : Matrix (Fin M) (Fin M) S :=
  1 + (X - 1).map i
theorem map_addM (i : R →+ S) (A B : Matrix (Fin M) (Fin M) R) :
    (A + B).map i = A.map i + B.map i := by
  ext a b
  simp
theorem map_mulM (i : R →+ S) (hi : ∀ x y, i (x * y) = i x * i y) (A B : Matrix (Fin M) (Fin M) R) :
    (A * B).map i = A.map i * B.map i := by
  ext a b
  simp [Matrix.mul_apply, map_sum, hi]
theorem map_zeroM (i : R →+ S) : (0 : Matrix (Fin M) (Fin M) R).map i = 0 := by
  ext a b
  simp
theorem liftM_one (i : R →+ S) : liftM i (1 : Matrix (Fin M) (Fin M) R) = 1 := by
  unfold liftM
  rw [sub_self, map_zeroM, add_zero]
theorem liftM_mul (i : R →+ S) (hi : ∀ x y, i (x * y) = i x * i y) (X Y : Matrix (Fin M) (Fin M) R) :
    liftM i (X * Y) = liftM i X * liftM i Y := by
  have h : X * Y - 1 = (X - 1) + (Y - 1) + (X - 1) * (Y - 1) := by noncomm_ring
  unfold liftM
  rw [h, map_addM, map_addM, map_mulM i hi]
  noncomm_ring
theorem cT_addM (c : R →+* R) (A B : Matrix (Fin M) (Fin M) R) :
    Formalism.UG.cT c (A + B) = Formalism.UG.cT c A + Formalism.UG.cT c B := by
  ext a b
  simp [Formalism.UG.cT]
theorem liftM_unitary (i : R →+ S) (hi : ∀ x y, i (x * y) = i x * i y) (c : R →+* R) (d : S →+* S)
    (hc : ∀ x, d (i x) = i (c x)) (J₁ : Matrix (Fin M) (Fin M) R) (J₂ : Matrix (Fin M) (Fin M) S)
    (hl : ∀ A : Matrix (Fin M) (Fin M) R, J₂ * A.map i = (J₁ * A).map i)
    (hr : ∀ A : Matrix (Fin M) (Fin M) R, A.map i * J₂ = (A * J₁).map i)
    (X : Matrix (Fin M) (Fin M) R) (hX : Formalism.UG.cT c X * J₁ * X = J₁) :
    Formalism.UG.cT d (liftM i X) * J₂ * liftM i X = J₂ := by
  obtain ⟨A, rfl⟩ : ∃ A, X = 1 + A := ⟨X - 1, by abel⟩
  have hA : (1 + A) - 1 = A := by abel
  set B := Formalism.UG.cT c A with hB
  have h0 : J₁ * A + B * J₁ + B * J₁ * A = 0 := by
    rw [cT_addM, Formalism.UG.cT_one, ← hB] at hX
    have e : (1 + B) * J₁ * (1 + A) - J₁ = J₁ * A + B * J₁ + B * J₁ * A := by noncomm_ring
    rw [← e, hX, sub_self]
  have hd : Formalism.UG.cT d (liftM i (1 + A)) = 1 + B.map i := by
    unfold liftM
    rw [hA, cT_addM, Formalism.UG.cT_one]
    congr 1
    ext a b
    simp [Formalism.UG.cT, hB, hc]
  rw [hd]
  unfold liftM
  rw [hA]
  have e : (1 + B.map i) * J₂ * (1 + A.map i) =
      J₂ + J₂ * A.map i + B.map i * J₂ + B.map i * J₂ * A.map i := by noncomm_ring
  rw [e, hr B, hl A, ← map_mulM i hi, add_assoc, add_assoc, ← map_addM, ← map_addM, ← add_assoc (J₁ * A), h0,
    map_zeroM, add_zero]
def liftH (i : R →+ S) (hi : ∀ x y, i (x * y) = i x * i y) :
    Matrix (Fin M) (Fin M) R →* Matrix (Fin M) (Fin M) S where
  toFun := liftM i
  map_one' := liftM_one i
  map_mul' := liftM_mul i hi
end Ring
section Tens
variable {F E K : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [Field K] [Algebra F K]
  [TopologicalSpace K]
theorem iB_tmul (P : PlaceMap F K) (a : K) (e : E) :
    iB P (a ⊗ₜ[F] e : K ⊗[F] E) = P.inj a ⊗ₜ[F] e := rfl
theorem iB_mul (P : PlaceMap F K) (x y : K ⊗[F] E) : iB P (x * y) = iB P x * iB P y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [add_mul, map_add, ha, hb]
  | tmul a e =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [mul_add, map_add, hp, hq]
    | tmul b f => simp only [Algebra.TensorProduct.tmul_mul_tmul, iB_tmul, map_mul]
theorem iB_sig (P : PlaceMap F K) (σ : E →ₐ[F] E) (x : K ⊗[F] E) :
    sigR (AF F) σ (iB P x) = iB P (sigR K σ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a e => rfl
theorem incl_mul_iB (P : PlaceMap F K) (t : E) (y : K ⊗[F] E) :
    inclR (AF F) t * iB P y = iB P (inclR K t * y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [mul_add, map_add, ha, hb]
  | tmul a e =>
    change ((1 : AF F) ⊗ₜ[F] t) * (P.inj a ⊗ₜ[F] e) = iB P (((1 : K) ⊗ₜ[F] t) * (a ⊗ₜ[F] e))
    simp only [Algebra.TensorProduct.tmul_mul_tmul, iB_tmul, one_mul]
end Tens
section Group
variable {F E K : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [Field K] [Algebra F K]
  [TopologicalSpace K]
def iBa (P : PlaceMap F K) : K ⊗[F] E →+ AF F ⊗[F] E := (iB P).toAddMonoidHom
theorem iBa_mul (P : PlaceMap F K) (x y : K ⊗[F] E) : iBa (E := E) P (x * y) = iBa P x * iBa P y := iB_mul P x y
theorem JR_mul_map (P : PlaceMap F K) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
    (A : Matrix (Fin M) (Fin M) (K ⊗[F] E)) :
    JR (AF F) J * A.map (iBa P) = (JR K J * A).map (iBa P) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, JR]
  exact Finset.sum_congr rfl fun k _ => incl_mul_iB P (J a k) (A k b)
theorem map_mul_JR (P : PlaceMap F K) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
    (A : Matrix (Fin M) (Fin M) (K ⊗[F] E)) :
    A.map (iBa P) * JR (AF F) J = (A * JR K J).map (iBa P) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, JR]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm, mul_comm (A a k)]
  exact incl_mul_iB P (J k b) (A a k)
def liftGL (P : PlaceMap F K) (M : ℕ) : GL (Fin M) (K ⊗[F] E) →* GL (Fin M) (AF F ⊗[F] E) :=
  Units.map (liftH (iBa P) (iBa_mul P))
theorem liftGL_mem (P : PlaceMap F K) (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
    (x : HR K σ J) : liftGL P M x.1 ∈ HR (AF F) σ J :=
  liftM_unitary (iBa P) (iBa_mul P) (sigR K σ) (sigR (AF F) σ) (iB_sig P σ) (JR K J) (JR (AF F) J)
    (JR_mul_map P J) (map_mul_JR P J) _ x.2
def liftHA (P : PlaceMap F K) (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E) :
    HA K σ J →* HA (AF F) σ J :=
  ((liftGL P M).comp (HR K σ J).subtype).codRestrict (HR (AF F) σ J) (liftGL_mem P σ J)
end Group
end GlobalTheory.CompanionTheory.SaGen.ExLift
namespace GlobalTheory.CompanionTheory.SaGen.ExLift
end GlobalTheory.CompanionTheory.SaGen.ExLift


