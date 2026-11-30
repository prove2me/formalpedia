-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.no_irreducible_at_noncompact_root_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:50:55.226848+00:00
-- url     : https://prove2.me/submissions/551e94a9-c38c-4618-b6ef-8c2b9f5e0b3d

import Definitions.hex_f5.hex_45.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_ExistsNonzeroPhysicalHighestWeightVectorTensFock
import Definitions.hex_c2.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SchSharpA
import Definitions.hex_b1.hex_e0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CsqDdPt
import Definitions.hex_68.hex_6e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_KernelLemma
import Definitions.hex_78.hex_fc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents
import Definitions.hex_98.hex_0e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_FockWeightWedgeLowerModes
import Theorems.hex_39.hex_3f.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_dirac_sharp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution {ε : Fin n → Bool} {lam : Fin n → ℝ} (hg : Gap3 ε lam)
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {E : Fin n → Fin n → Module.End ℂ M}
    (hE : IsGlRep E) (hU : IsInfUnitary ε E) {a b : Fin n} (hab : a < b) (hε : ε a ≠ ε b)
    {W : Submodule ℂ M} (hW : IsKIrrHW ε E (lowK ε lam - root a b) W)
    (hc : ∀ v ∈ W, casimir E v = (casVal lam : ℂ) • v) : False := by
  have hP : phSum {(a, b)} = root a b := by simp [phSum]
  refine dirac_sharp hg hE hU (Ph := {(a, b)}) ?_ (singleton_nonempty _) (by rw [hP]; exact hW) hc
  intro x hx
  rw [mem_singleton] at hx
  subst hx
  exact ⟨hab, hε⟩
end ReciprocityTheory.ChartRestriction.DS.TRGap
