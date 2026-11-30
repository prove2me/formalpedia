-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.pol_deg_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:29:19.390144+00:00
-- url     : https://prove2.me/submissions/2004d5ae-bbc7-44e5-ac2d-8a78ce8b7a11

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Theorems.hex_79.hex_39.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_mem_Pol_iff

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
theorem _root_.solution {R ι : Type} [CommRing R] {n : ℕ} {d : ι → ℕ} {g : MvPolynomial (ι × Fin n) R}
    (hg : g ∈ Pol R n d) (h0 : g ≠ 0) (i : ι) (hi : ∀ c, (i, c) ∉ g.vars) : d i = 0 := by
  obtain ⟨m0, hm0⟩ := MvPolynomial.ne_zero_iff.mp h0
  have hm : m0 ∈ g.support := MvPolynomial.mem_support_iff.mpr hm0
  have := mem_Pol_iff.mp hg m0 hm i
  rw [← this]
  unfold multideg
  refine Finset.sum_eq_zero fun c _ => ?_
  by_contra hc
  exact hi c ((mem_vars_iff_mem_support _).mpr ⟨m0, hm, Finsupp.mem_support_iff.mpr hc⟩)
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
