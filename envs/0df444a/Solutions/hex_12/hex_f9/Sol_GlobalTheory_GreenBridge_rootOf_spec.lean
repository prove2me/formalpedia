-- Prove2me | solution 1 for GlobalTheory.GreenBridge.rootOf_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:28:21.699056+00:00
-- url     : https://prove2.me/submissions/e0ed226b-c6e1-41f6-8f8d-0b761ba58e5b

import Mathlib
import Definitions.hex_13.hex_d4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenRegularCharacters_7e37b0d3a96055e0
import Definitions.hex_58.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalCharExistsOfGreen
import Definitions.hex_f3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixedMemRange
import Definitions.hex_49.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumRangeEqRoots
import Theorems.hex_0e.hex_63.Thm_GlobalTheory_GreenBridge_mem_rootsBar_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GreenBridge
open Polynomial Formalism.CyclotomicNorms GlobalTheory.GLq
open scoped Classical
variable {g : ℕ} [hg : Fact g.Prime]
namespace GlobalTheory.GreenBridge
theorem _root_.solution {d : ℕ} {P : (ZMod g)[X]} (hP : IsPrimeLab d P) : aeval (rootOf P) P = 0 := by
  have hP0 := hP.2.1.ne_zero
  have hex : ∃ x, x ∈ rootsBar P := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero (Fbar g) P (degree_pos_of_irreducible hP.2.1).ne'
    exact ⟨z, (mem_rootsBar_iff hP0).2 hz⟩
  rw [rootOf, dif_pos hex]
  exact (mem_rootsBar_iff hP0).1 hex.choose_spec
end GlobalTheory.GreenBridge
