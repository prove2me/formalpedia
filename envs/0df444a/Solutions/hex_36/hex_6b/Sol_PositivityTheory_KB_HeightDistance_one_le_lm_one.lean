-- Prove2me | solution 1 for PositivityTheory.KB.HeightDistance.one_le_lm_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:31:13.605435+00:00
-- url     : https://prove2.me/submissions/b72de64c-c80e-411c-9b93-06fed8505b89

import Definitions.hex_85.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ActLPos
import Definitions.hex_2a.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeightContinuity_MatrixTupleDistortionBoundOne
import Definitions.hex_ab.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Detlow
import Definitions.hex_f0.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeightContinuity_MatrixTupleDistortionPos
import Theorems.hex_8b.hex_09.Thm_PositivityTheory_KB_HeightDistance_le_lm
import Theorems.hex_eb.hex_37.Thm_PositivityTheory_KB_HeightDistance_one_le_norm_place
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open NumberField Matrix UpperTheory.V.KT Filter Topology
open scoped ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.HeightDistance
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.HeightDistance
theorem _root_.solution [IsTotallyComplex L] (hN : 1 ≤ N) :
    1 ≤ lm (fun _ : InfinitePlace L => (1 : Matrix (Fin N) (Fin N) ℂ)) := by
  apply le_lm hN
  intro y hy
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hy (funext h)
  obtain ⟨w, hw⟩ := one_le_norm_place (y i) hi
  unfold tv nsq
  simp only [Matrix.one_mulVec]
  calc (1 : ℝ) ≤ ‖toR y w i‖ ^ 2 := hw
    _ ≤ ∑ j, ‖toR y w j‖ ^ 2 :=
        Finset.single_le_sum (f := fun j => ‖toR y w j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    _ ≤ ∑ v, ∑ j, ‖toR y v j‖ ^ 2 :=
        Finset.single_le_sum (f := fun v => ∑ j, ‖toR y v j‖ ^ 2)
          (fun v _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ w)
end PositivityTheory.KB.HeightDistance
