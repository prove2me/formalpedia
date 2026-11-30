-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.ff_physFock
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:08:02.642135+00:00
-- url     : https://prove2.me/submissions/9e4c5c84-174f-49dd-bd00-d7388bc0c842

import Definitions.hex_d2.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_IsPhysSet
import Definitions.hex_ab.hex_ca.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdMatConjTranspose
import Theorems.hex_01.hex_d8.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_map_contractLeft

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution (k : Matrix (Fin n) (Fin n) ℂ) {x : Fock n} (hx : x ∈ physFock ε) :
    ff ε k x ∈ physFock ε := by
  simp only [physFock, Submodule.mem_iInf, LinearMap.mem_ker] at hx ⊢
  intro i a hia
  have hproj : (LinearMap.proj (R := ℂ) (φ := fun _ : Fin n × Fin n => ℂ) (i, a)) ∘ₗ adPhys ε k =
      LinearMap.proj (i, a) := by
    refine LinearMap.ext fun u => ?_
    have hp : ¬ IsPhys ε (i, a) := hia
    simp [adPhys, Matrix.mulVec, dotProduct, adMat, hp]
  have h := map_contractLeft (adPhys ε k) (LinearMap.proj (i, a)) x
  rw [hproj] at h
  simp only [cmFock, ff] at hx ⊢
  rw [← h, hx i a hia, map_zero]
end ReciprocityTheory.ChartRestriction.DS.TRGap
