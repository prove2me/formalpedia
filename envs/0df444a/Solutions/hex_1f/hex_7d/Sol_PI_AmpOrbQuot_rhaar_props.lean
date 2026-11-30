-- Prove2me | solution 1 for PI.AmpOrbQuot.rhaar_props
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:13:41.929135+00:00
-- url     : https://prove2.me/submissions/30254b66-b7eb-437a-aba3-9ca3d34c2381

import Definitions.hex_0d.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_IsClosedRStab
import Definitions.hex_fa.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_ContinuousAtInvOfUh
import Theorems.hex_03.hex_be.Thm_PI_AmpOrbQuot_rs_emb
import Theorems.hex_99.hex_1b.Thm_PI_AmpOrbQuot_rs_back
import Theorems.hex_d5.hex_7b.Thm_PI_AmpOrbQuot_rs_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Measure Topology
open scoped ENNReal
noncomputable section
open PI PI.AmpOrbQuot
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon
variable {k r : ℕ}
variable {g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} {μR : Measure (Mt k r)}
namespace PI.AmpOrbQuot
theorem _root_.solution (hg : g ∈ UH (Hpk k r)) (hμ : IsHaarOn (RStab k r g) μR) :
    (∀ C : Set (Mt k r), IsCompact C → μR C < ⊤) ∧
      (∀ U : Set (Mt k r), IsOpen U → (U ∩ RS k r g).Nonempty → μR U ≠ 0) := by
  haveI : Fact (g ∈ UH (Hpk k r)) := ⟨hg⟩
  obtain ⟨c, hc1, hc2, hν⟩ := rs_smul hμ
  have hback := rs_back hμ.2.2.1
  refine ⟨?_, ?_⟩
  · intro C hC
    have hpc : IsCompact ((Subtype.val : RT k r g → Mt k r) ⁻¹' C) := by
      rw [Subtype.isCompact_iff, Set.image_preimage_eq_inter_range, Subtype.range_coe]
      exact hC.inter_right (isClosed_RS g)
    rw [← hback, Measure.map_apply (rs_emb g).measurable hC.measurableSet, hν, Measure.smul_apply,
      smul_eq_mul]
    exact ENNReal.mul_lt_top hc2.lt_top hpc.measure_lt_top
  · rintro U hU ⟨x, hxU, hxR⟩
    rw [← hback, Measure.map_apply (rs_emb g).measurable hU.measurableSet, hν, Measure.smul_apply,
      smul_eq_mul]
    exact mul_ne_zero hc1 ((hU.preimage continuous_subtype_val).measure_ne_zero haar ⟨⟨x, hxR⟩, hxU⟩)
end PI.AmpOrbQuot
