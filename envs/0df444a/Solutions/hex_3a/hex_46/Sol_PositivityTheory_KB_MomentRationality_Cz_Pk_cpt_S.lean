-- Prove2me | solution 1 for PositivityTheory.KB.MomentRationality.Cz.Pk.cpt_S
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:04:08.198125+00:00
-- url     : https://prove2.me/submissions/c085b9aa-0612-4041-8b75-6acea318f21e

import Definitions.hex_a2.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_OmG
import Definitions.hex_9b.hex_fb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_ContVal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Cz PositivityTheory.KB.MomentRationality.Cz.Pk
variable {ι : Type} {N : ℕ}
namespace PositivityTheory.KB.MomentRationality.Cz.Pk
theorem _root_.solution (T : ℝ) (m : Fin N → ℤ) : IsCompact
    {s : {s : Fin N → ℝ // ∑ i, s i = 0} | Cone T s.1 ∧ ∀ i, (m i : ℝ) ≤ s.1 i ∧ s.1 i ≤ m i + 1} := by
  have hemb : Topology.IsClosedEmbedding (Subtype.val : {s : Fin N → ℝ // ∑ i, s i = 0} → (Fin N → ℝ)) :=
    (isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const).isClosedEmbedding_subtypeVal
  have hbox : IsCompact {s : Fin N → ℝ | Cone T s ∧ ∀ i, (m i : ℝ) ≤ s i ∧ s i ≤ m i + 1} := by
    refine (isCompact_univ_pi fun i => isCompact_Icc (a := (m i : ℝ)) (b := m i + 1)).of_isClosed_subset ?_ ?_
    · have hc1 : IsClosed {s : Fin N → ℝ | Cone T s} := by
        have : {s : Fin N → ℝ | Cone T s} = ⋂ i : Fin N, ⋂ j : Fin N, ⋂ (_ : (j : ℕ) = i + 1),
            {s : Fin N → ℝ | s j ≤ s i + T} := by
          ext s; simp [Cone]
        rw [this]
        exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
          isClosed_le (continuous_apply j) ((continuous_apply i).add continuous_const)
      have hc2 : IsClosed {s : Fin N → ℝ | ∀ i, (m i : ℝ) ≤ s i ∧ s i ≤ m i + 1} := by
        have : {s : Fin N → ℝ | ∀ i, (m i : ℝ) ≤ s i ∧ s i ≤ m i + 1} = ⋂ i : Fin N,
            ({s : Fin N → ℝ | (m i : ℝ) ≤ s i} ∩ {s | s i ≤ m i + 1}) := by
          ext s; simp
        rw [this]
        exact isClosed_iInter fun i => (isClosed_le continuous_const (continuous_apply i)).inter
          (isClosed_le (continuous_apply i) continuous_const)
      exact hc1.inter hc2
    · intro s hs
      simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
      exact hs.2
  exact hemb.isCompact_preimage hbox
end PositivityTheory.KB.MomentRationality.Cz.Pk
