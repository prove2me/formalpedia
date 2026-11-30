-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_DualStackedExcBaseLe_proof_d222fe26f67d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:39:43.822246+00:00
-- url     : https://prove2.me/submissions/bbdccfe7-52dd-423d-bc5d-8316990102b7

import Mathlib
import Definitions.hex_73.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLead
import Definitions.hex_0b.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcBaseLe
import Theorems.hex_e0.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalBaseBound_centre_mem_7790b5c19bf8

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open StackedExceptionalBaseBound
namespace GroundTheory.Heights₂.Heights
namespace DualStackedExcBaseLe
theorem _root_.solution (hBihom : DualStackedGraphBihomog.Statement)
    (hLead : DualStackedExcLeadForm.Statement) : DualStackedExcBaseLe.Statement := by
  intro K _ _ i F F' T _ _ b b' a hi hlt hcov hab k _ α M hres
  refine sup_le ?_ ?_
  · intro f hf
    obtain ⟨s, g, rfl, hg⟩ := hBihom K i F F' T b b' a hab f hf
    rw [linPrime, RingHom.mem_ker, map_sum]
    exact Finset.sum_eq_zero fun p hp =>
      hLead K i F F' T b b' a hi hlt hcov hab k α M hres p.1 p.2 (g p) (hg p hp).1 (hg p hp).2
  · rw [Ideal.span_le, Set.range_subset_iff]
    exact centre_mem hab hres
end DualStackedExcBaseLe
end GroundTheory.Heights₂.Heights
