-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.ringDataObjects.absIrr_of_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T22:15:29.012195+00:00
-- url     : https://prove2.me/submissions/c8d3c201-b61c-4bef-9320-fe003cc71d6b

import Definitions.hex_53.hex_e4.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_ChainFromPrimitiveData
import Definitions.hex_ae.hex_66.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_RingObjectsExist
import Definitions.hex_e2.hex_9c.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_DeltaRing
import Definitions.hex_df.hex_b4.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_DensityPointOfCornerSimple
import Definitions.hex_9e.hex_d8.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_Density
import Definitions.hex_5d.hex_1d.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_CornerSimple
import Definitions.hex_eb.hex_8c.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_MemCcIdealIffForall
import Definitions.hex_9a.hex_a8.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_LengthKerOfDetEqZero
import Definitions.hex_6c.hex_5d.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_AbsIrrOfSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.ringDataObjects
open Formalism.NG Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities Formalism.RepresentationBoundsCohomology.BR
namespace Formalism.RepresentationBoundsCohomology.ringDataObjects
theorem _root_.solution {k : Type} [Field k] {n : Type} [Fintype n] [DecidableEq n] {G : Type}
    (ρ : G → Matrix n n k) (h : ∀ i j, Matrix.single i j (1 : k) ∈ Submodule.span k (Set.range ρ)) :
    AbsIrr ρ := by
  constructor
  · intro W hW
    have hall : ∀ A ∈ Submodule.span k (Set.range ρ), ∀ v ∈ W, A.mulVec v ∈ W := by
      intro A hA
      induction hA using Submodule.span_induction with
      | mem A hA => obtain ⟨g, rfl⟩ := hA; exact hW g
      | zero => intro v _; rw [Matrix.zero_mulVec]; exact W.zero_mem
      | add A B _ _ hA hB => intro v hv; rw [Matrix.add_mulVec]; exact W.add_mem (hA v hv) (hB v hv)
      | smul c A _ hA => intro v hv; rw [Matrix.smul_mulVec]; exact W.smul_mem c (hA v hv)
    by_cases hb : W = ⊥
    · exact Or.inl hb
    right
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff W).mp hb
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra hc
      exact hv0 (funext fun j => by_contra fun hj => hc ⟨j, hj⟩)
    have hs : ∀ i, Pi.single i (1 : k) ∈ W := by
      intro i
      have h1 := W.smul_mem (v j)⁻¹ (hall _ (h i j) v hv)
      have h2 : (v j)⁻¹ • (Matrix.single i j (1 : k)).mulVec v = Pi.single i (1 : k) := by
        funext a
        by_cases ha : a = i
        · subst ha
          simp [Matrix.mulVec, dotProduct, Matrix.single_apply, hj]
        · simp [Matrix.mulVec, dotProduct, ha, Ne.symm ha]
      rwa [h2] at h1
    refine eq_top_iff.mpr fun w _ => ?_
    have h3 : w = ∑ i, w i • Pi.single i (1 : k) := by
      funext a
      simp [Finset.sum_apply, Pi.single_apply]
    rw [h3]
    exact W.sum_mem fun i _ => W.smul_mem _ (hs i)
  · intro M hM
    have hall : ∀ A ∈ Submodule.span k (Set.range ρ), M * A = A * M := by
      intro A hA
      induction hA using Submodule.span_induction with
      | mem A hA => obtain ⟨g, rfl⟩ := hA; exact hM g
      | zero => simp
      | add A B _ _ hA hB => rw [mul_add, add_mul, hA, hB]
      | smul c A _ hA => rw [Matrix.mul_smul, Matrix.smul_mul, hA]
    obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_iff_commute_single'.mpr
      (fun i j => (hall _ (h i j)).symm)
    exact ⟨c, by rw [← hc, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]⟩
end Formalism.RepresentationBoundsCohomology.ringDataObjects
