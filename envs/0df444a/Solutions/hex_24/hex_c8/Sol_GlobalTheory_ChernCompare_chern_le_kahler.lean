-- Prove2me | solution 1 for GlobalTheory.ChernCompare.chern_le_kahler
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:53:28.465816+00:00
-- url     : https://prove2.me/submissions/e10e6709-72be-4cbc-8fc8-b4ad0b10f3ff

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_5f.hex_80.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffMulOfTsupport
import Definitions.hex_03.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormBoundedByPositivePotential
import Theorems.hex_4a.hex_b4.Thm_GlobalTheory_ChernCompare_formAt_chart
import Theorems.hex_08.hex_7e.Thm_GlobalTheory_ChernCompare_local_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.ChernCompare
noncomputable section
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace GlobalTheory.ChernCompare
theorem _root_.solution : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : FinHolAtlas e X) (P Q : LocPot X), IsPotential A P → IsPotential A Q → IsPosPot A Q →
    ∃ C : ℝ, 0 < C ∧ ∀ ψ : OpenPartialHomeomorph X (Fin e → ℂ), IsCompatChart A ψ →
      ∀ z ∈ ψ.target, ∀ w, |formAt ψ P z w| ≤ C * formAt ψ Q z w := by
  intro e X _ _ _ A P Q hP hQ hQp
  choose j N hNo hyN hNs C hC hb using fun y => local_bound hP hQ hQp y
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover N hNo
    (fun y _ => Set.mem_iUnion.2 ⟨y, hyN y⟩)
  refine ⟨∑ y ∈ t, C y + 1,
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun y _ => (hC y).le) one_pos, ?_⟩
  intro ψ hψ z hz w
  obtain ⟨y0, hy0t, hy0⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ (ψ.symm z)))
  have hs := hNs y0 hy0
  rw [formAt_chart P hP hψ (j y0) hz hs, formAt_chart Q hQ hψ (j y0) hz hs]
  have h1 := hb y0 (ψ.symm z) hy0 (fderiv ℂ (A.chart (j y0) ∘ ψ.symm) z w)
  have hQ0 : 0 ≤ formAt (A.chart (j y0)) Q (A.chart (j y0) (ψ.symm z))
      (fderiv ℂ (A.chart (j y0) ∘ ψ.symm) z w) := by
    have := (abs_nonneg _).trans h1
    exact (mul_nonneg_iff_of_pos_left (hC y0)).1 this
  have hle : C y0 ≤ ∑ y ∈ t, C y + 1 :=
    (Finset.single_le_sum (fun y _ => (hC y).le) hy0t).trans (le_add_of_nonneg_right zero_le_one)
  exact h1.trans (mul_le_mul_of_nonneg_right hle hQ0)
end GlobalTheory.ChernCompare
