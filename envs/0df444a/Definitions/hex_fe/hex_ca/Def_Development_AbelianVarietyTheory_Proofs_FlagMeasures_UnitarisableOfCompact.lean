-- Prove2me | Definitions.hex_fe.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitarisableOfCompact
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitarisableOfCompact
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T11:46:49.277506+00:00
-- url     : https://prove2.me/theorems/feca5f64-6021-57ea-87b5-00b0bccc144d
-- title:
--   Unitarisable Of Compact
-- statement:
--   Definitions and structural lemmas for Unitarisable Of Compact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitarisableOfCompact.lean

import Mathlib
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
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
open MeasureTheory GlobalTheory.Dec
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace GlobalTheory.UniTrick
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
def crd (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    V ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ V)) :=
  (Module.finBasis ℂ V).equivFun.trans (WithLp.linearEquiv 2 ℂ (Fin (Module.finrank ℂ V) → ℂ)).symm
theorem continuous_lin {ι : Type} [Fintype ι] (ρ : Representation ℂ G V)
    (hρ : ∀ (φ : V →ₗ[ℂ] ℂ) (v : V), Continuous fun g => φ (ρ g v))
    (f : V →ₗ[ℂ] EuclideanSpace ℂ ι) (v : V) : Continuous fun g => f (ρ g v) := by
  have h : ∀ i, Continuous fun g => (f (ρ g v)) i := fun i =>
    hρ ((EuclideanSpace.proj i : EuclideanSpace ℂ ι →L[ℂ] ℂ).toLinearMap ∘ₗ f) v
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi h)
variable [MeasurableSpace G] [BorelSpace G]
def avgF (μ : Measure G) (ρ : Representation ℂ G V) (v w : V) : ℂ :=
  ∫ g, ⟪crd V (ρ g⁻¹ v), crd V (ρ g⁻¹ w)⟫_ℂ ∂μ
theorem continuous_crd_inv (ρ : Representation ℂ G V)
    (hρ : ∀ (φ : V →ₗ[ℂ] ℂ) (v : V), Continuous fun g => φ (ρ g v)) (v : V) :
    Continuous fun g : G => crd V (ρ g⁻¹ v) :=
  (continuous_lin ρ hρ (crd V).toLinearMap v).comp continuous_inv
variable [CompactSpace G]
theorem integrable_avg (μ : Measure G) [IsFiniteMeasure μ] (ρ : Representation ℂ G V)
    (hρ : ∀ (φ : V →ₗ[ℂ] ℂ) (v : V), Continuous fun g => φ (ρ g v)) (v w : V) :
    Integrable (fun g => ⟪crd V (ρ g⁻¹ v), crd V (ρ g⁻¹ w)⟫_ℂ) μ :=
  ((continuous_crd_inv ρ hρ v).inner (continuous_crd_inv ρ hρ w)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
theorem avgF_self (μ : Measure G) (ρ : Representation ℂ G V) (v : V) :
    avgF μ ρ v v = ((∫ g, ‖crd V (ρ g⁻¹ v)‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  rw [avgF, ← integral_complex_ofReal]
  congr 1
  funext g
  rw [inner_self_eq_norm_sq_to_K]
  push_cast
  rfl
def core (μ : Measure G) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] (ρ : Representation ℂ G V)
    (hρ : ∀ (φ : V →ₗ[ℂ] ℂ) (v : V), Continuous fun g => φ (ρ g v)) : InnerProductSpace.Core ℂ V where
  inner v w := avgF μ ρ v w
  conj_inner_symm v w := by
    simp only [avgF]
    rw [← integral_conj]
    congr 1
    funext g
    exact inner_conj_symm _ _
  re_inner_nonneg v := by
    rw [avgF_self, RCLike.re_to_complex, Complex.ofReal_re]
    exact integral_nonneg fun _ => sq_nonneg _
  add_left u v w := by
    simp only [avgF, map_add, inner_add_left]
    exact integral_add (integrable_avg μ ρ hρ u w) (integrable_avg μ ρ hρ v w)
  smul_left v w r := by
    simp only [avgF, map_smul, inner_smul_left]
    exact integral_const_mul _ _
  definite v hv := by
    rw [avgF_self, Complex.ofReal_eq_zero] at hv
    have hc : Continuous fun g : G => ‖crd V (ρ g⁻¹ v)‖ ^ 2 := (continuous_crd_inv ρ hρ v).norm.pow 2
    have h1 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).1 hv
    have h2 : ‖crd V (ρ (1 : G)⁻¹ v)‖ ^ 2 = 0 := congrFun ((hc.ae_eq_iff_eq μ continuous_zero).1 h1) 1
    simp only [inv_one, map_one, Module.End.one_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, pow_eq_zero_iff, norm_eq_zero] at h2
    exact (crd V).map_eq_zero_iff.1 h2
end GlobalTheory.UniTrick
namespace GlobalTheory
end GlobalTheory


