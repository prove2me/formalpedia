-- Prove2me | solution 1 for GlobalTheory.FibreInvariance.isDxDq_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:46:20.993156+00:00
-- url     : https://prove2.me/submissions/22e9fe33-bfcf-4774-b658-1af52842db55

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_c6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFibreFamilyEqAtContinuityPoint
import Definitions.hex_fb.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBorelSectionUnitaryOrbitQuadric
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_2c.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianNormFibreMeasureFiniteInvariant
import Theorems.hex_e8.hex_e9.Thm_GlobalTheory_FibreInvariance_qf_continuous
import Theorems.hex_50.hex_f0.Thm_GlobalTheory_FibreInvariance_qf_act
import Theorems.hex_43.hex_3d.Thm_GlobalTheory_FibreInvariance_map_volume_act
import Theorems.hex_6e.hex_82.Thm_GlobalTheory_FibreInvariance_act_ne_zero_iff
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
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
open MeasureTheory Matrix Filter Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.FibreInvariance
variable {P Q : ℕ}
namespace GlobalTheory.FibreInvariance
theorem _root_.solution {fib : ℝ → Measure (Sp P Q)} (h : IsDxDq fib) (g : UpqT P Q) :
    IsDxDq fun t => (fib t).map (act g) := by
  have hm : Measurable (act g) := (continuous_act g).measurable
  have hO : IsOpen {x : Sp P Q | x ≠ 0} := isOpen_ne
  have hU : act g ⁻¹' {x : Sp P Q | x ≠ 0} = {x | x ≠ 0} := by
    ext x
    exact act_ne_zero_iff g x
  have hpre : ∀ t : ℝ, act g ⁻¹' (qf ⁻¹' {id t} ∩ {x : Sp P Q | x ≠ 0}) =
      qf ⁻¹' {id t} ∩ {x | x ≠ 0} := by
    intro t
    rw [Set.preimage_inter, hU, ← Set.preimage_comp]
    congr 1
    ext x
    simp only [Set.mem_preimage, Function.comp_apply, qf_act]
  have hS : ∀ t : ℝ, MeasurableSet (qf ⁻¹' {id t} ∩ {x : Sp P Q | x ≠ 0}) := fun t =>
    (qf_continuous.measurable (measurableSet_singleton _)).inter hO.measurableSet
  have h' : IsFibreFamily (dx P Q) qf id {x | x ≠ 0} volume Set.univ fib := h
  obtain ⟨h1, h2, h3⟩ := h'
  show IsFibreFamily (dx P Q) qf id {x | x ≠ 0} volume Set.univ fun t => (fib t).map (act g)
  refine ⟨fun t => ?_, fun φ hφ => ?_, fun φ hφc hφs hφU => ?_⟩
  · dsimp only
    rw [Measure.map_apply hm (hS t).compl, Set.preimage_compl, hpre t]
    exact h1 t
  · dsimp only
    simp_rw [lintegral_map hφ hm]
    rw [← h2 (fun v => φ (act g v)) (hφ.comp hm)]
    have hdx : (dx P Q).map (act g) = dx P Q := by
      unfold dx
      rw [Measure.map_smul, map_volume_act]
    conv_lhs => rw [← hdx]
    rw [setLIntegral_map hO.measurableSet hφ hm, hU]
  · have hc : Continuous (φ ∘ act g) := hφc.comp (continuous_act g)
    have hs : HasCompactSupport (φ ∘ act g) := hφs.comp_homeomorph (actHomeo g)
    have hU' : tsupport (φ ∘ act g) ⊆ {x | x ≠ 0} := by
      intro x hx
      exact (act_ne_zero_iff g x).1 (hφU (tsupport_comp_subset_preimage φ (continuous_act g) hx))
    obtain ⟨hi, hcont⟩ := h3 _ hc hs hU'
    refine ⟨fun b hb => ?_, ?_⟩
    · exact (integrable_map_measure hφc.aestronglyMeasurable hm.aemeasurable).2 (hi b hb)
    · have he : (fun b => ∫ v, φ v ∂((fib b).map (act g))) = fun b => ∫ v, (φ ∘ act g) v ∂(fib b) := by
        funext b
        exact integral_map hm.aemeasurable hφc.aestronglyMeasurable
      dsimp only
      rw [he]
      exact hcont
end GlobalTheory.FibreInvariance
