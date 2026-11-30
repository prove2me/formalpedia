-- Prove2me | solution 1 for GlobalTheory.PoincarePotOn.poincarePot_isPotentialOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:14:40.621261+00:00
-- url     : https://prove2.me/submissions/4dd81ba5-c677-4d9f-8b33-2bedfcbadd42

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_b7.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialSmoothOffDivisorStatement
import Definitions.hex_ff.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincarePotentialIsPotential
import Theorems.hex_62.hex_68.Thm_GlobalTheory_PoincarePotOn_exp_one_le_rComp
import Theorems.hex_c6.hex_9d.Thm_GlobalTheory_T_boundary_potential_smooth_off_divisor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff
open GlobalTheory GlobalTheory.PoincarePotOn
namespace GlobalTheory.PoincarePotOn
theorem _root_.solution : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X)
    (K : LocPot X) {m : ℕ} (L : Fin m → LocPot X) (s : Fin m → X → X → ℂ) (D : Fin m → Set X)
    (c : ℝ), IsPotential A K → IsBoundary A L s D →
    IsPotentialOn A (⋃ i, D i)ᶜ (poincarePot K L s c) := by
  intro e X _ A K m L s D c hK hB
  refine ⟨fun x j => ?_, fun x x' y hy => ?_⟩
  · have hcompat : IsCompatChart A (A.chart j) := fun k => ⟨A.holo k j, A.holo j k⟩
    have hKs : ContDiffOn ℝ ∞ (K.φ x ∘ (A.chart j).symm)
        ((A.chart j).target ∩ (A.chart j).symm ⁻¹' ((poincarePot K L s c).U x ∩ (⋃ i, D i)ᶜ)) :=
      (hK.1 x j).mono (fun z hz => ⟨hz.1, hz.2.1.1⟩)
    have hu : ContDiffOn ℝ ∞
        ((fun y => -(c / 2) * ∑ i, Real.log (rComp L s i y)) ∘ (A.chart j).symm)
        ((A.chart j).target ∩ (A.chart j).symm ⁻¹' ((poincarePot K L s c).U x ∩ (⋃ i, D i)ᶜ)) := by
      intro z hz
      apply ContDiffAt.contDiffWithinAt
      have hnot : ∀ i, (A.chart j).symm z ∉ D i := fun i hi =>
        hz.2.2 (Set.mem_iUnion.2 ⟨i, hi⟩)
      have hsum : ContDiffAt ℝ ∞
          (fun z => ∑ i, Real.log (rComp L s i ((A.chart j).symm z))) z := by
        apply ContDiffAt.sum
        intro i _
        exact (GlobalTheory.T.boundary_potential_smooth_off_divisor A L s D hB i (A.chart j) hcompat z hz.1 (hnot i)).log
          (ne_of_gt (lt_of_lt_of_le (Real.exp_pos 1) (exp_one_le_rComp A L s D hB i _)))
      exact contDiffAt_const.mul hsum
    exact hKs.add hu
  · obtain ⟨W, hW, hyW, G, hG, hGe⟩ := hK.2 x x' y ⟨hy.1.1.1, hy.1.2.1⟩
    refine ⟨W, hW, hyW, G, hG, fun z hz => ?_⟩
    have hz' := hGe z ⟨⟨hz.1.1.1, hz.1.1.2.1⟩, hz.1.2.1⟩
    change K.φ x z + (-(c / 2) * ∑ i, Real.log (rComp L s i z)) -
      (K.φ x' z + (-(c / 2) * ∑ i, Real.log (rComp L s i z))) = _
    rw [← hz']
    ring
end GlobalTheory.PoincarePotOn
