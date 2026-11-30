-- Prove2me | solution 1 for PositivityTheory.KB.CentralizerFixed.continuousOn_pullback_centralScaling_simplexParam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:37:17.887141+00:00
-- url     : https://prove2.me/submissions/0c759809-679f-4340-9309-5c70de3ce523

import Definitions.hex_76.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_AvCongr
import Definitions.hex_9c.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_ContinuousOnPullbackCentralScalingSimplexParam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.CentralizerFixed
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
variable {q : ℕ} (v : InfinitePlace L → ℝ) (ω : Form (HS L N) q)
variable {v ω}
namespace PositivityTheory.KB.CentralizerFixed
theorem _root_.solution (hmem : ∀ (y : Fin (q + 1) → Pos L N) (t : Fin q → ℝ), (∀ j, 0 ≤ t j) → ∑ j, t j ≤ 1 →
      (y 0).1 + ∑ j, t j • ((y j.succ).1 - (y 0).1) ∈ Pos L N)
    (F1 : ContinuousOn (fun p : ℝ × HS L N => pb (sc (p.1 • v)) ω p.2) (Set.univ ×ˢ Pos L N))
    (y : Fin (q + 1) → Pos L N) : ContinuousOn (fun p : ℝ × (Fin q → ℝ) =>
      pb (sc (p.1 • v)) ω ((y 0).1 + ∑ j, p.2 j • ((y j.succ).1 - (y 0).1))
        (fun j => (y j.succ).1 - (y 0).1)) (Set.univ ×ˢ Smp q) := by
  have hφ : Continuous fun p : ℝ × (Fin q → ℝ) =>
      ((p.1, (y 0).1 + ∑ j, p.2 j • ((y j.succ).1 - (y 0).1)) : ℝ × HS L N) := by fun_prop
  have hc := F1.comp (s := Set.univ ×ˢ Smp q) hφ.continuousOn
    (fun (p : ℝ × (Fin q → ℝ)) (hp : p ∈ Set.univ ×ˢ Smp q) =>
      Set.mk_mem_prod trivial (hmem y p.2 hp.2.1 hp.2.2))
  rw [Function.comp_def] at hc
  have hd := (ContinuousAlternatingMap.apply ℝ (HS L N) ℝ (fun j => (y j.succ).1 - (y 0).1)).continuous.comp_continuousOn hc
  rw [Function.comp_def] at hd
  simpa only [ContinuousAlternatingMap.apply_apply] using hd
end PositivityTheory.KB.CentralizerFixed
