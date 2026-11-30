-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Robba.isUnit_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:36:14.922594+00:00
-- url     : https://prove2.me/submissions/db13776c-65af-4938-860e-11431a251610

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Theorems.hex_c7.hex_4b.Thm_GroundTheory_PAdicHodge_Robba_mem_bounded_of_mul_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {K}
open GroundTheory.PAdicHodge.Robba
namespace GroundTheory.PAdicHodge.Robba
theorem _root_.solution {f : Robba K} :
    IsUnit f ↔ ∃ g : (bounded K)ˣ, ((g : bounded K) : Robba K) = f := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : (u : Robba K) ∈ bounded K := mem_bounded_of_mul_eq_one u.mul_inv
    have h2 : ((u⁻¹ : (Robba K)ˣ) : Robba K) ∈ bounded K := mem_bounded_of_mul_eq_one u.inv_mul
    exact ⟨⟨⟨u, h1⟩, ⟨_, h2⟩, Subtype.ext u.mul_inv, Subtype.ext u.inv_mul⟩, rfl⟩
  · rintro ⟨g, rfl⟩
    exact (Units.map (bounded K).subtype.toMonoidHom g).isUnit
end GroundTheory.PAdicHodge.Robba
