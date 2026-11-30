-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.PlaneGramSpan.comb_of_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:17:36.359055+00:00
-- url     : https://prove2.me/submissions/6d744370-81b3-4de6-9bcd-91efe58bc7d9

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_89.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardFilterValLt
import Definitions.hex_5f.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrSpanG
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.PlaneGramSpan
open Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.G.Joints.PlaneGramSpan
theorem _root_.solution {ι : Type} [Fintype ι] {σ : Type} (Ψ0 : ι → MvPolynomial σ O) (s : Set ι)
    (F0 : MvPolynomial σ O) (h : F0 ∈ Submodule.span O (Ψ0 '' s)) :
    ∃ l : ι → O, (∀ b, l b ≠ 0 → b ∈ s) ∧ MvPolynomial.map (algebraMap O (KK O)) F0 =
      ∑ b, algebraMap O (KK O) (l b) • MvPolynomial.map (algebraMap O (KK O)) (Ψ0 b) := by
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination O).1 h
  refine ⟨fun b => l b, fun b hb => ?_, ?_⟩
  · exact (Finsupp.mem_supported O l).1 hl (Finsupp.mem_support_iff.2 hb)
  · rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype l (fun i a => a • Ψ0 i) (fun i => zero_smul _ _), map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, map_mul, map_C]
end Formalism.MainNotions.G.Joints.PlaneGramSpan
