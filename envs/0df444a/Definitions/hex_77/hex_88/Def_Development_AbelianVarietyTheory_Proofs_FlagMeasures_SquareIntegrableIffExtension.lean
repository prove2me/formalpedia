-- Prove2me | Definitions.hex_77.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SquareIntegrableIffExtension
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_SquareIntegrableIffExtension
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T22:10:36.657993+00:00
-- url     : https://prove2.me/theorems/77889951-92dc-5d11-8ea5-58c89af1f36d
-- title:
--   Square Integrable Iff Extension
-- statement:
--   Definitions and structural lemmas for Square Integrable Iff Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SquareIntegrableIffExtension.lean

import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace ENNReal
noncomputable section
namespace GlobalTheory.SqIntSU
variable {n : ℕ}
def circleBorelMS : MeasurableSpace Circle := borel Circle
attribute [local instance] circleBorelMS
theorem circleBorelSpace : BorelSpace Circle := ⟨rfl⟩
attribute [local instance] circleBorelSpace
theorem circle_star_mul (z : Circle) : star (z : ℂ) * z = 1 := by
  rw [Complex.star_def, Complex.conj_mul', Circle.norm_coe]
  norm_num
theorem circle_mul_star (z : Circle) : (z : ℂ) * star (z : ℂ) = 1 := by
  rw [mul_comm]
  exact circle_star_mul z
section Scal
variable (ε : Fin n → Bool)
def unitScalar (z : Circle) : UJ ε :=
  ⟨⟨(z : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ), star (z : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ),
    by rw [smul_mul_smul_comm, circle_mul_star, Matrix.one_mul, one_smul],
    by rw [smul_mul_smul_comm, circle_star_mul, Matrix.one_mul, one_smul]⟩, by
    show ((z : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ * Jm ε * ((z : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) = Jm ε
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_smul, circle_star_mul, circle_mul_star, one_smul]⟩
theorem umat_unitScalar (z : Circle) : umat (unitScalar ε z) = (z : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := rfl
theorem unitScalar_comm (z : Circle) (g : UJ ε) : unitScalar ε z * g = g * unitScalar ε z := by
  apply Subtype.ext
  apply Units.ext
  show umat (unitScalar ε z) * umat g = umat g * umat (unitScalar ε z)
  rw [umat_unitScalar, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]
theorem unitScalar_mul (a b : Circle) : unitScalar ε (a * b) = unitScalar ε a * unitScalar ε b := by
  apply Subtype.ext
  apply Units.ext
  show ((a * b : Circle) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) =
    ((a : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) * ((b : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))
  rw [Circle.coe_mul, smul_mul_smul_comm, Matrix.one_mul]
theorem unitScalar_one : unitScalar ε 1 = 1 := by
  apply Subtype.ext
  apply Units.ext
  show ((1 : Circle) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) = 1
  rw [Circle.coe_one, one_smul]
theorem isClosed_special : IsClosed (SUJ ε : Set (UJ ε)) :=
  isClosed_eq (Units.continuous_val.comp continuous_subtype_val).matrix_det continuous_const
theorem locallyCompact_special : LocallyCompactSpace (SUJ ε) :=
  (isClosed_special ε).isClosedEmbedding_subtypeVal.locallyCompactSpace
attribute [local instance] locallyCompact_special
theorem secondCountable_special : SecondCountableTopology (SUJ ε) :=
  Topology.IsInducing.subtypeVal.secondCountableTopology
attribute [local instance] secondCountable_special
theorem sigmaCompact_special : SigmaCompactSpace (SUJ ε) :=
  sigmaCompactSpace_of_locallyCompact_secondCountable
attribute [local instance] sigmaCompact_special
def scalarMul : Circle × SUJ ε →* UJ ε where
  toFun p := unitScalar ε p.1 * (p.2 : UJ ε)
  map_one' := by
    show unitScalar ε 1 * 1 = 1
    rw [unitScalar_one, one_mul]
  map_mul' := by
    rintro ⟨a, g⟩ ⟨b, h⟩
    show unitScalar ε (a * b) * ((g * h : SUJ ε) : UJ ε) = unitScalar ε a * (g : UJ ε) * (unitScalar ε b * (h : UJ ε))
    calc unitScalar ε (a * b) * ((g * h : SUJ ε) : UJ ε) = unitScalar ε a * (unitScalar ε b * (g : UJ ε)) * (h : UJ ε) := by
          rw [Subgroup.coe_mul, unitScalar_mul]
          simp only [mul_assoc]
      _ = unitScalar ε a * ((g : UJ ε) * unitScalar ε b) * (h : UJ ε) := by rw [unitScalar_comm ε b (g : UJ ε)]
      _ = unitScalar ε a * (g : UJ ε) * (unitScalar ε b * (h : UJ ε)) := by simp only [mul_assoc]
def circleHaar : Measure Circle := Measure.haarMeasure ⊤
theorem circleHaar_isHaar : circleHaar.IsHaarMeasure := by
  unfold circleHaar
  infer_instance
attribute [local instance] circleHaar_isHaar
theorem circleHaar_finite : IsFiniteMeasure circleHaar := CompactSpace.isFiniteMeasure
attribute [local instance] circleHaar_finite
end Scal
end GlobalTheory.SqIntSU
noncomputable section
namespace GlobalTheory.SqIntSU
attribute [local instance] circleBorelMS circleBorelSpace locallyCompact_special secondCountable_special sigmaCompact_special
end GlobalTheory.SqIntSU


