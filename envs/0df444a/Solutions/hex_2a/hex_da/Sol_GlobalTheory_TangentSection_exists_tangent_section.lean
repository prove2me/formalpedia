-- Prove2me | solution 1 for GlobalTheory.TangentSection.exists_tangent_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:18:40.318945+00:00
-- url     : https://prove2.me/submissions/384015e9-1911-4fd9-94f9-74904632e2a7

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_fb.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBorelSectionUnitaryOrbitQuadric
import Definitions.hex_97.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsTangentBorelSectionQuadric
import Theorems.hex_55.hex_ae.Thm_GlobalTheory_TangentSection_tanMat_spec
import Theorems.hex_11.hex_0f.Thm_GlobalTheory_TangentSection_measurable_tanMat
import Theorems.hex_4d.hex_d2.Thm_GlobalTheory_TangentSection_tanMat_sub_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_dd.hex_9f.Thm_GlobalTheory_UpqTopology_isClosedEmbedding_mat
import Theorems.hex_a4.hex_49.Thm_GlobalTheory_UpqTopology_range_mat
import Theorems.hex_9c.hex_51.Thm_GlobalTheory_UpqTopology_upq_lcsc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TangentSection
open MeasureTheory Matrix Filter Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding
  GlobalTheory.CompactDualQuot GlobalTheory.QuadricSection
variable {P Q P' Q' : ℕ}
namespace GlobalTheory.TangentSection
theorem _root_.solution : ∀ (P Q P' Q' : ℕ)
    (e : Option (Fin P' ⊕ Fin Q') ≃ (Fin P ⊕ Fin Q)), ∃ σ : Sp P Q → UpqT P Q,
    IsSection (sg (e none)) (baseVec e) σ ∧ ∀ y : Sp P Q, qf y = sg (e none) → y (e none) ≠ -1 →
      (∀ b, ‖UpqT.mat (σ y) (e none) (e (some b))‖ = ‖y (e (some b))‖) ∧
      ∀ a b, ‖(UpqT.mat (σ y) - 1) (e (some a)) (e (some b))‖ =
        ‖y (e (some a))‖ * ‖y (e (some b))‖ / ‖1 + y (e none)‖ := by
  intro P Q P' Q' e
  have hex : ∀ y, ∃ g : UpqT P Q, UpqT.mat g = tanMat (e none) y := fun y => by
    have : tanMat (e none) y ∈ Set.range (UpqT.mat (P := P) (Q := Q)) := by
      rw [GlobalTheory.UpqTopology.range_mat]; exact (tanMat_spec _ y).1
    exact this
  choose s hs using hex
  have hne : ∀ b, e (some b) ≠ e none := fun b h => by simpa using e.injective h
  refine ⟨s, ⟨?_, fun y hy => ?_⟩, fun y h1 h2 => ⟨fun b => ?_, fun a b => ?_⟩⟩
  · have : BorelSpace (UpqT P Q) := (GlobalTheory.UpqTopology.upq_lcsc P Q).2.2.2.2.1
    have he : MeasurableEmbedding
        (β := (Fin P ⊕ Fin Q) → (Fin P ⊕ Fin Q) → ℂ) (UpqT.mat (P := P) (Q := Q)) :=
      Topology.IsClosedEmbedding.measurableEmbedding
        (β := (Fin P ⊕ Fin Q) → (Fin P ⊕ Fin Q) → ℂ) GlobalTheory.UpqTopology.isClosedEmbedding_mat
    refine he.measurable_comp_iff.1 ?_
    refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
    simpa only [Function.comp, hs] using measurable_tanMat (e none) i j
  · rw [act, hs]; exact (tanMat_spec _ y).2 hy
  · have h := tanMat_sub_one (e none) (e none) (e (some b)) y h1 h2 (hne b)
    rw [Matrix.sub_apply, Matrix.one_apply_ne (hne b).symm, sub_zero, Pi.single_eq_same] at h
    have h0 : ‖1 + y (e none)‖ ≠ 0 := norm_ne_zero_iff.2 fun h => h2 (by linear_combination h)
    rw [hs, h]
    field_simp
  · rw [hs, tanMat_sub_one (e none) _ _ y h1 h2 (hne b), Pi.single_eq_of_ne (hne a), zero_add]
end GlobalTheory.TangentSection
