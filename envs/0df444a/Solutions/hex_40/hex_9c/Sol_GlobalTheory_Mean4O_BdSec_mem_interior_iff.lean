-- Prove2me | solution 1 for GlobalTheory.Mean4O.BdSec.mem_interior_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:41:51.974801+00:00
-- url     : https://prove2.me/submissions/b014224a-3fdc-4101-9225-2c9ef9620351

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_31.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegrableOnOfNormLeSumAbsLogAddLogLog
import Definitions.hex_30.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtLogNorm
import Theorems.hex_e7.hex_1c.Thm_ReciprocityTheory_AnForm_P_LeviFormBoundaryTopology_bdry_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.Mean4O
open ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.P.LeviFormBoundaryTopology
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.Mean4O
open GlobalTheory.Mean4O.BdSec
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X} {L : LocPot X} {s : X → X → ℂ}
namespace GlobalTheory.Mean4O.BdSec
theorem _root_.solution (hS : IsSection A L s) (x : X) (j : Fin A.n) {y : Fin e → ℂ}
    (hy : y ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' L.U x) :
    (A.chart j).symm y ∈ interior (bdry s) ↔ ∀ᶠ z in 𝓝 y, s x ((A.chart j).symm z) = 0 := by
  rw [mem_interior_iff_mem_nhds, ← (A.chart j).symm.map_nhds_eq hy.1, mem_map]
  refine eventually_congr ?_
  filter_upwards [((A.chart j).isOpen_inter_preimage_symm (L.isOpen_U x)).mem_nhds hy] with z hz
  exact bdry_iff hS hz.2
end GlobalTheory.Mean4O.BdSec
