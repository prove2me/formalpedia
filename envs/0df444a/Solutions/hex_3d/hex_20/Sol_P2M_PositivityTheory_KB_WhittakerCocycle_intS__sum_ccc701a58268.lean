-- Prove2me | solution 1 for P2M_PositivityTheory_KB_WhittakerCocycle_intS__sum_ccc701a58268
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:36:15.707811+00:00
-- url     : https://prove2.me/submissions/18d0715e-9a17-49cf-83d9-eede4b14ae2e

import Definitions.hex_dd.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_SimplexMem
import Definitions.hex_1b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_IntegrableOnSimp
import Theorems.hex_db.hex_6f.Thm_PositivityTheory_KB_WhittakerCocycle_integrableOn_simp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.WhittakerCocycle
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace PositivityTheory.KB.WhittakerCocycle
theorem _root_.solution {U : Set V} (hU : Convex ℝ U) {q : ℕ} {ι : Type} (s : Finset ι) (a : ι → ℝ)
    (ω : ι → V → V [⋀^Fin q]→L[ℝ] ℝ) (hω : ∀ i ∈ s, ContinuousOn (ω i) U) {y : Fin (q + 1) → V}
    (hy : ∀ j, y j ∈ U) :
    intS' (∑ i ∈ s, a i • ω i) y = ∑ i ∈ s, a i * intS' (ω i) y := by
  unfold intS'
  have e : ∀ t : Fin q → ℝ, ((∑ i ∈ s, a i • ω i) (y 0 + ∑ j, t j • (y j.succ - y 0)) fun j => y j.succ - y 0)
      = ∑ i ∈ s, a i * ω i (y 0 + ∑ j, t j • (y j.succ - y 0)) (fun j => y j.succ - y 0) := by
    intro t
    simp [Finset.sum_apply, ContinuousAlternatingMap.sum_apply]
  simp_rw [e]
  have hs := integral_finset_sum (μ := volume.restrict (simp' q)) s
    fun i hi => (integrableOn_simp hU (hω i hi) hy).const_mul (a i)
  unfold simp' at hs
  rw [hs]
  simp_rw [integral_const_mul]
end PositivityTheory.KB.WhittakerCocycle
