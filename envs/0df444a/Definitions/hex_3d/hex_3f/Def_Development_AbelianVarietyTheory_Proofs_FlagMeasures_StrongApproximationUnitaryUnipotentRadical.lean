-- Prove2me | Definitions.hex_3d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrongApproximationUnitaryUnipotentRadical
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrongApproximationUnitaryUnipotentRadical
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T13:32:41.043656+00:00
-- url     : https://prove2.me/theorems/3d3f257a-14c4-5df7-ab27-deff37dc3c6e
-- title:
--   Strong Approximation Unitary Unipotent Radical
-- statement:
--   Definitions and structural lemmas for Strong Approximation Unitary Unipotent Radical, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StrongApproximationUnitaryUnipotentRadical.lean

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_65.hex_93.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TwoStepUnipotentCompactModSubring
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open Formalism.MainNotions.S Matrix NumberField Topology Filter
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.UnipApprox
section Ring
open GlobalTheory.TwoStepUnipotent
variable {S : Type} [Ring S]
def Cond (st : S →+ S) (e g : S) : Prop :=
  st g * g = 1 ∧ (g - 1) * e = 0 ∧ (1 - e) * (g - 1) * (1 - st e) = 0
end Ring
section Mat
open Formalism.UG
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]
def adj (s : A →+* A) (J K : Matrix n n A) : Matrix n n A →+ Matrix n n A where
  toFun x := K * cT s x * J
  map_zero' := by simp [cT]
  map_add' x y := by simp [cT, Matrix.map_add, Matrix.transpose_add, mul_add, add_mul]
theorem adj_apply (s : A →+* A) (J K x : Matrix n n A) : adj s J K x = K * cT s x * J := rfl
theorem adj_unitary {s : A →+* A} {J K : Matrix n n A} (hJK : J * K = 1) (g : Matrix n n A) :
    adj s J K g * g = 1 ↔ cT s g * J * g = J := by
  rw [adj_apply]
  constructor
  · intro h
    have := congrArg (J * ·) h
    simpa only [← mul_assoc, hJK, one_mul, mul_one] using this
  · intro h
    rw [mul_assoc, mul_assoc, ← mul_assoc (cT s g), h, mul_eq_one_comm.1 hJK]
end Mat
section Arith
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end Arith
section Inst
open Formalism.UG
theorem unitary_conj_iff {n : Type} [Fintype n] [DecidableEq n] {P Q J D : Matrix n n ℂ} (h : P * Q = 1)
    (hD : Pᴴ * J * P = D) (u : Matrix n n ℂ) :
    (Q * u * P)ᴴ * D * (Q * u * P) = D ↔ cT (starRingEnd ℂ) u * J * u = J := by
  have h' : Qᴴ * Pᴴ = 1 := by rw [← conjTranspose_mul, h, conjTranspose_one]
  have e : (Q * u * P)ᴴ * D * (Q * u * P) = Pᴴ * (uᴴ * J * u) * P := by
    rw [← hD]
    simp only [conjTranspose_mul, mul_assoc]
    rw [← mul_assoc Qᴴ, h', one_mul, ← mul_assoc P Q, h, one_mul]
  rw [e, show cT (starRingEnd ℂ) u = uᴴ from rfl]
  refine ⟨fun k => ?_, fun k => by rw [k, hD]⟩
  have := congrArg (fun m => Qᴴ * m * Q) (k.trans hD.symm)
  simp only [mul_assoc, h, mul_one] at this
  simpa only [← mul_assoc, h', one_mul] using this
variable (I : AutInst)
abbrev Bf : Type := I.E ⊗[I.F] Af I.F
abbrev inc : I.E →+* Bf I := inclE (F := I.F) (Af I.F)
abbrev sf : Bf I →+* Bf I := sigR I.cm.sig (Af I.F)
abbrev MA : Type := (InfinitePlace I.F → Matrix (Fin I.n) (Fin I.n) ℂ) × Matrix (Fin I.n) (Fin I.n) (Bf I)
def diag : Matrix (Fin I.n) (Fin I.n) I.E →+* MA I :=
  (RingHom.pi fun v => (I.φ v).mapMatrix).prod (inc I).mapMatrix
abbrev adjE := adj (starRingEnd I.E) I.J I.J⁻¹
abbrev adjV (v : InfinitePlace I.F) := adj (starRingEnd ℂ) (I.J.map (I.φ v)) (I.J⁻¹.map (I.φ v))
abbrev adjF := adj (sf I) (I.J.map (inc I)) (I.J⁻¹.map (inc I))
def adjA : MA I →+ MA I :=
  (AddMonoidHom.pi fun v => (adjV I v).comp (Pi.evalAddMonoidHom _ v)).prodMap (adjF I)
theorem mul_inv_J : I.J * I.J⁻¹ = 1 := Matrix.mul_nonsing_inv _ I.J_det.isUnit
theorem mul_inv_J_map {A : Type} [CommRing A] (ι : I.E →+* A) : I.J.map ι * I.J⁻¹.map ι = 1 := by
  rw [← Matrix.map_mul, mul_inv_J, Matrix.map_one _ (map_zero ι) (map_one ι)]
theorem frame_mul_inv (v) : I.P v * (I.P v)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (I.P_unit v))
theorem frame_inv_mul (v) : (I.P v)⁻¹ * I.P v = 1 := mul_eq_one_comm.1 (frame_mul_inv I v)
def toMA : I.GA →* MA I where
  toFun x := (fun v => I.P v * uMat (x.1 v) * (I.P v)⁻¹, I.fmat x.2)
  map_one' := Prod.ext (funext fun v => by
    change I.P v * 1 * (I.P v)⁻¹ = 1
    rw [mul_one, frame_mul_inv]) rfl
  map_mul' x y := Prod.ext (funext fun v => by
    change I.P v * (uMat (x.1 v) * uMat (y.1 v)) * (I.P v)⁻¹ =
      I.P v * uMat (x.1 v) * (I.P v)⁻¹ * (I.P v * uMat (y.1 v) * (I.P v)⁻¹)
    simp only [mul_assoc]
    rw [← mul_assoc (I.P v)⁻¹, frame_inv_mul, one_mul]) rfl
def atPlace (v : InfinitePlace I.F) : MA I →* Matrix (Fin I.n) (Fin I.n) ℂ where
  toFun g := (I.P v)⁻¹ * g.1 v * I.P v
  map_one' := by
    change (I.P v)⁻¹ * 1 * I.P v = 1
    rw [mul_one, frame_inv_mul]
  map_mul' x y := by
    change (I.P v)⁻¹ * (x.1 v * y.1 v) * I.P v = _
    simp only [mul_assoc]
    rw [← mul_assoc (I.P v), frame_mul_inv, one_mul]
theorem unitary_inf {g : MA I} (h : adjA I g * g = 1) (v : InfinitePlace I.F) :
    Formalism.REAL.inUJ (I.ε v) (atPlace I v g) :=
  have h1 : adjV I v (g.1 v) * g.1 v = 1 := congrFun (congrArg Prod.fst h) v
  (unitary_conj_iff (frame_mul_inv I v) (I.P_spec v) (g.1 v)).2 ((adj_unitary (mul_inv_J_map I _) _).1 h1)
theorem unitary_fin {g : MA I} (h : adjA I g * g = 1) :
    cT (sf I) g.2 * I.J.map (inc I) * g.2 = I.J.map (inc I) :=
  have h1 : adjF I g.2 * g.2 = 1 := congrArg Prod.snd h
  (adj_unitary (mul_inv_J_map I _) _).1 h1
def finPart : MA I →* Matrix (Fin I.n) (Fin I.n) (Bf I) := MonoidHom.snd _ _
theorem mem_Gf {g : GL (Fin I.n) (Bf I)} {m : Matrix (Fin I.n) (Fin I.n) (Bf I)} (hm : g.val = m)
    (h : cT (sf I) m * I.J.map (inc I) * m = I.J.map (inc I)) : g ∈ UPts I.cm.sig I.J (Af I.F) := by
  subst hm
  exact h
def ofMA (g : (MA I)ˣ) (h : adjA I g * g = 1) : I.GA :=
  (fun v => ⟨Units.map (atPlace I v) g, unitary_inf I h v⟩,
    ⟨Units.map (finPart I) g, mem_Gf I rfl (unitary_fin I h)⟩)
variable {I}
end Inst
section Top
open Formalism.UG
variable (I : AutInst)
def intM : Set (Matrix (Fin I.n) (Fin I.n) (Bf I)) := {m | ∀ i j, m i j ∈ IntAf I.F I.E}
variable [TopologicalSpace (Bf I)] [IsTopologicalRing (Bf I)]
end Top
end GlobalTheory.UnipApprox


