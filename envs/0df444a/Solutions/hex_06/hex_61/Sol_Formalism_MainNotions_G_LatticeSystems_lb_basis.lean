-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.lb_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T06:16:31.947171+00:00
-- url     : https://prove2.me/submissions/03569caa-279c-43a7-93d8-27479b43dc73

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_b5.hex_6f.Thm_Formalism_GradedWeylDivisibility_bidetDominance
import Theorems.hex_34.hex_a8.Thm_Formalism_GradedWeylDivisibility_sSBasis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (R : Type) [CommRing R] [IsDomain R] (k n : ℕ) (ν : Fin n → ℕ) :
    ∃ b : ssIdx k n ν → MvPolynomial (Fin k × Fin n) R,
      IsWeightBasis R k n ν b (fun m => rowWt m.1) ∧
      ∀ (m : ssIdx k n ν) (r : ℕ),
        (∑ a : Fin k with a.val < r, rowWt m.1 a) ≤ ∑ t : Fin n with t.val < r, ν t := by
  obtain ⟨b, hb, h2⟩ := sSBasis R k n ν
  refine ⟨b, hb, fun m r => ?_⟩
  obtain ⟨hdeg, hlc, K, sz, hsz, I, hshape, -, hbm⟩ := h2 m
  have hmem : m.1 ∈ (bideterminant R sz hsz I).support := by
    rw [← hbm, MvPolynomial.mem_support_iff]
    have h3 : (colLex k n).leadingCoeff (b m) =
        MvPolynomial.coeff ((colLex k n).degree (b m)) (b m) := rfl
    rw [hdeg] at h3
    rw [← h3, hlc]
    exact one_ne_zero
  have h4 := (bidetDominance R k n K sz hsz I m.1 hmem).1 r
  rw [hshape] at h4
  exact h4
end Formalism.MainNotions.G.LatticeSystems
