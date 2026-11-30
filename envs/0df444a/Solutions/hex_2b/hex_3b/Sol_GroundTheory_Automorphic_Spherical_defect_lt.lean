-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.defect_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T15:26:49.174179+00:00
-- url     : https://prove2.me/submissions/94b4237f-12ef-4e11-991a-d80dd5fbd23a

import Mathlib
import Definitions.hex_a8.hex_28.Def_GroundTheory_AutomorphicForms_SatakeNormalized
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
import Theorems.hex_eb.hex_2f.Thm_GroundTheory_Automorphic_Spherical_eq_of_tailSum_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open MeasureTheory GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra
open GroundTheory.Automorphic.Spherical
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution {l ν : Fin n → ℤ} (h : DomLE l ν) (hne : l ≠ ν) : defect l < defect ν := by
  obtain ⟨m, hm, hlt⟩ : ∃ m, ∃ hm : m ≤ n, tailSum ν hm < tailSum l hm := by
    by_contra hcon
    push Not at hcon
    exact hne (eq_of_tailSum_eq fun m hm => le_antisymm (hcon m hm) (h.1 m hm))
  have hn : (0 : ℤ) < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      exact absurd (funext fun i => i.elim0) hne
    · exact_mod_cast h0
  refine Finset.sum_lt_sum (fun m _ => ?_) ⟨⟨m, Nat.lt_succ_iff.2 hm⟩, Finset.mem_univ _, ?_⟩
  · rw [h.2]
    have := h.1 _ (Nat.lt_succ_iff.1 m.2)
    nlinarith
  · rw [h.2]
    have : tailSum ν (Nat.lt_succ_iff.1 (Nat.lt_succ_iff.2 hm)) <
        tailSum l (Nat.lt_succ_iff.1 (Nat.lt_succ_iff.2 hm)) := hlt
    nlinarith
end GroundTheory.Automorphic.Spherical
