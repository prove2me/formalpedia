-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.li_graded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:47:56.221527+00:00
-- url     : https://prove2.me/submissions/713b4d13-3f62-492c-baaf-47897a0b5d3f

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Theorems.hex_bb.hex_9a.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_li_coeff_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution {R : Type} [CommRing R] {σ ι κ : Type} (f : ι → MvPolynomial σ R) (d : ι → κ)
    (T : κ → Set (σ →₀ ℕ)) (hT : ∀ k k' m, m ∈ T k → m ∈ T k' → k = k')
    (hmem : ∀ x, f x ∈ restrictSupport R (T (d x)))
    (hli : ∀ k, LinearIndependent R (fun x : {x // d x = k} => f x)) : LinearIndependent R f := by
  classical
  rw [linearIndependent_iff']
  intro s g hs x0 hx0
  have hfil : ∑ x ∈ s with d x = d x0, g x • f x = 0 := by
    ext m
    rw [coeff_sum, coeff_zero]
    by_cases hm : m ∈ T (d x0)
    · have h0 := congrArg (coeff m) hs
      rw [coeff_sum, coeff_zero] at h0
      rw [Finset.sum_filter]
      refine Eq.trans ?_ h0
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with hx
      · rfl
      · rw [coeff_smul, li_coeff_zero (hmem x) (fun h => hx (hT _ _ m h hm)), smul_zero]
    · refine Finset.sum_eq_zero fun x hx => ?_
      rw [coeff_smul, li_coeff_zero (hmem x) (by rw [(Finset.mem_filter.mp hx).2]; exact hm), smul_zero]
  have hk : ∑ x ∈ s.subtype (fun x => d x = d x0), g x • f x = 0 := by
    rw [Finset.sum_subtype_eq_sum_filter (f := fun x => g x • f x)]; exact hfil
  exact (linearIndependent_iff'.mp (hli (d x0))) _ (fun x => g x) hk ⟨x0, rfl⟩ (Finset.mem_subtype.mpr hx0)
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
