-- Prove2me | Definitions.hex_82.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MeasurePreservingGlue
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MeasurePreservingGlue
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T01:11:27.995871+00:00
-- url     : https://prove2.me/theorems/82a6566f-c01e-50b8-ae8a-df5925e6bc8b
-- title:
--   Measure Preserving Glue
-- statement:
--   Definitions and structural lemmas for Measure Preserving Glue, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MeasurePreservingGlue.lean

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_de.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ActionCoordinates
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_aa.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqIsMulRightInvariant
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_1a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyCompactDualHaar
import Definitions.hex_de.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LintegralComplexEqLintegralSqrtMulExpStatement
import Definitions.hex_62.hex_87.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFibreFamilyEqAtContinuityPointStatement
import Definitions.hex_1b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBorelSectionUnitaryOrbitQuadricStatement
import Definitions.hex_3c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FourierInversionHaarSymmFormStatement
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
namespace GlobalTheory.RealPlaceCompare
open MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke
open scoped ENNReal
variable {P Q P' Q' : ℕ}
def rho (j : Fin P ⊕ Fin Q) (x : PerpendicularEmbedding.Sp P Q) : ℝ :=
  Complex.normSq (x j) / ∑ i, Complex.normSq (x i)
def glue (j : Fin P ⊕ Fin Q) (p : ℂ × ({i // i ≠ j} → ℂ)) : PerpendicularEmbedding.Sp P Q :=
  fun i => if h : i = j then p.1 else p.2 ⟨i, h⟩
theorem herm_add_left (x y z : PerpendicularEmbedding.Sp P Q) :
    PerpendicularEmbedding.herm (x + y) z = PerpendicularEmbedding.herm x z + PerpendicularEmbedding.herm y z := by
  simp only [PerpendicularEmbedding.herm, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
theorem herm_smul_left (a : ℂ) (x z : PerpendicularEmbedding.Sp P Q) :
    PerpendicularEmbedding.herm (a • x) z = a * PerpendicularEmbedding.herm x z := by
  simp only [PerpendicularEmbedding.herm, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_sub, Finset.mul_sum]
theorem herm_star (x z : PerpendicularEmbedding.Sp P Q) : star (PerpendicularEmbedding.herm x z) = PerpendicularEmbedding.herm z x := by
  simp [PerpendicularEmbedding.herm, mul_comm]
def realForm (e : ℝ) (P Q : ℕ) : PerpendicularEmbedding.Sp P Q →ₗ[ℝ] PerpendicularEmbedding.Sp P Q →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => e * (2 * (PerpendicularEmbedding.herm x y).re))
    (fun x y z => by rw [herm_add_left, Complex.add_re]; ring)
    (fun a x z => by
      rw [← Complex.coe_smul, herm_smul_left, Complex.re_ofReal_mul, smul_eq_mul]; ring)
    (fun x y z => by
      rw [← herm_star (y + z), ← herm_star y, ← herm_star z, herm_add_left]; simp; ring)
    (fun a x z => by
      rw [← Complex.coe_smul, ← herm_star _ x, ← herm_star z, herm_smul_left]; simp; ring)
def inlMap (P Q : ℕ) : (Fin P → ℂ) →ₗ[ℂ] PerpendicularEmbedding.Sp P Q where
  toFun u := Sum.elim u 0
  map_add' u v := by funext i; rcases i with i | i <;> simp
  map_smul' a v := by funext i; rcases i with i | i <;> simp
def inrMap (P Q : ℕ) : (Fin Q → ℂ) →ₗ[ℂ] PerpendicularEmbedding.Sp P Q where
  toFun u := Sum.elim 0 u
  map_add' u v := by funext i; rcases i with i | i <;> simp
  map_smul' a v := by funext i; rcases i with i | i <;> simp
def PointClauses (c : CDHaar) (P Q P' Q' : ℕ) (β : ℝ) (x₀ : ActionCoordinates.Wsp P Q) : Prop :=
  (∀ y : ActionCoordinates.Wsp P Q, ActionCoordinates.qf y = β → ∃ g : UpqT P Q, ActionCoordinates.act g⁻¹ x₀ = y) ∧
  (∃ (j : ActionCoordinates.Wsp P' Q' →ₗ[ℂ] ActionCoordinates.Wsp P Q) (ι : UpqT P' Q' → UpqT P Q),
    ActionCoordinates.IsPerpFrame x₀ j ι) ∧
  ∀ (j : ActionCoordinates.Wsp P' Q' →ₗ[ℂ] ActionCoordinates.Wsp P Q) (ι : UpqT P' Q' → UpqT P Q),
    ActionCoordinates.IsPerpFrame x₀ j ι →
      Set.range ι = {g | ActionCoordinates.act g x₀ = x₀} ∧
      ∀ (fib : ℝ → Measure (ActionCoordinates.Wsp P Q)), ActionCoordinates.IsDxDq β fib →
        ∀ s : ActionCoordinates.Wsp P Q → UpqT P Q, (∀ y, ActionCoordinates.qf y = β → ActionCoordinates.act (s y)⁻¹ x₀ = y) →
          ∀ f : UpqT P Q → ℝ≥0∞, Measurable f →
            ∫⁻ g, f g ∂(c.cd P Q) =
              (ActionCoordinates.cM (P + Q))⁻¹ *
                ∫⁻ y in {y | ActionCoordinates.qf y = β}, (∫⁻ g', f (ι g' * s y) ∂(c.cd P' Q')) ∂(fib β)
end GlobalTheory.RealPlaceCompare


