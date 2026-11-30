-- Prove2me | Definitions.hex_78.hex_35.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SchurOrthogonalitySquareIntegrable
-- name    : Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SchurOrthogonalitySquareIntegrable
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T04:43:27.340551+00:00
-- url     : https://prove2.me/theorems/7835b2fd-f52c-5e16-ad7d-94b5e1c4674e
-- title:
--   Schur Orthogonality Square Integrable
-- statement:
--   Definitions and structural lemmas for Schur Orthogonality Square Integrable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/SchurOrthogonalitySquareIntegrable.lean

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_4b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HilbertSchurUnitaryIrreducibleScalar
import Definitions.hex_61.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SchurOrthogonalityIndefiniteUnitaryGroup
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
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
open MeasureTheory
open scoped InnerProductSpace
namespace GlobalTheory
namespace Published
def SchurOrthogonalitySquareIntegrable : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    [μ.IsMulRightInvariant]
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : G →* (H →L[ℂ] H)),
    (∀ g v, ‖π g v‖ = ‖v‖) →
    (∀ v, Continuous fun g => π g v) →
    (∀ S : Submodule ℂ H, IsClosed (S : Set H) → (∀ g, ∀ v ∈ S, π g v ∈ S) → S = ⊥ ∨ S = ⊤) →
    (∃ v₀ w₀ : H, v₀ ≠ 0 ∧ w₀ ≠ 0 ∧ MemLp (fun g => ⟪w₀, π g v₀⟫_ℂ) 2 μ) →
    (∀ v w : H, MemLp (fun g => ⟪w, π g v⟫_ℂ) 2 μ) ∧
    ∃ d : ℝ, 0 < d ∧ ∀ v w v' w' : H,
      Integrable (fun g => ⟪w, π g v⟫_ℂ * star ⟪w', π g v'⟫_ℂ) μ ∧
      ∫ g, ⟪w, π g v⟫_ℂ * star ⟪w', π g v'⟫_ℂ ∂μ = ⟪v', v⟫_ℂ * ⟪w, w'⟫_ℂ / (d : ℂ)
end Published
namespace SqIntRep
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type} [Group G] [MeasurableSpace G] {μ : Measure G}
def coefGraph (μ : Measure G) (π : G → (H →L[ℂ] H)) (w : H) :
    Submodule ℂ (WithLp 2 (H × Lp ℂ 2 μ)) where
  carrier := {p | (p.snd : G → ℂ) =ᵐ[μ] fun g => ⟪w, π g p.fst⟫_ℂ}
  zero_mem' := by
    change ((0 : Lp ℂ 2 μ) : G → ℂ) =ᵐ[μ] fun g => ⟪w, π g 0⟫_ℂ
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with g hg
    rw [hg, map_zero, inner_zero_right, Pi.zero_apply]
  add_mem' := by
    intro a b ha hb
    change ((a.snd + b.snd : Lp ℂ 2 μ) : G → ℂ) =ᵐ[μ] fun g => ⟪w, π g (a.fst + b.fst)⟫_ℂ
    filter_upwards [Lp.coeFn_add a.snd b.snd, ha, hb] with g h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, map_add, inner_add_right]
  smul_mem' := by
    intro c a ha
    change ((c • a.snd : Lp ℂ 2 μ) : G → ℂ) =ᵐ[μ] fun g => ⟪w, π g (c • a.fst)⟫_ℂ
    filter_upwards [Lp.coeFn_smul c a.snd, ha] with g h1 h2
    rw [h1, Pi.smul_apply, h2, map_smul, inner_smul_right, smul_eq_mul]
example [MeasurableSpace Circle] [BorelSpace Circle] : ∃ π : Circle →* (ℂ →L[ℂ] ℂ),
    (∀ g, π g 1 = g) ∧ (∀ g v, ‖π g v‖ = ‖v‖) ∧ (∀ v, Continuous fun g => π g v) ∧
    (∀ S : Submodule ℂ ℂ, IsClosed (S : Set ℂ) → (∀ g, ∀ v ∈ S, π g v ∈ S) → S = ⊥ ∨ S = ⊤) ∧
    ∃ v₀ w₀ : ℂ, v₀ ≠ 0 ∧ w₀ ≠ 0 ∧
      MemLp (fun g => ⟪w₀, π g v₀⟫_ℂ) 2 (Measure.haar : Measure Circle) := by
  let π : Circle →* (ℂ →L[ℂ] ℂ) :=
    { toFun := fun g => (g : ℂ) • (1 : ℂ →L[ℂ] ℂ)
      map_one' := by simp
      map_mul' := fun a b => by simp [smul_smul, mul_comm] }
  have hπ : ∀ g v, π g v = (g : ℂ) * v := fun g v => rfl
  have hc : ∀ v, Continuous fun g => π g v := fun v => by
    simp only [hπ]
    exact continuous_subtype_val.mul continuous_const
  refine ⟨π, fun g => by simp [hπ], fun g v => by rw [hπ, norm_mul, Circle.norm_coe, one_mul], hc,
    fun S _ _ => Ideal.eq_bot_or_top S, 1, 1, one_ne_zero, one_ne_zero, ?_⟩
  refine MemLp.of_bound (continuous_const.inner (hc 1)).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun g => ?_)
  rw [hπ, mul_one, RCLike.inner_apply, map_one, mul_one, Circle.norm_coe]
end SqIntRep
end GlobalTheory


