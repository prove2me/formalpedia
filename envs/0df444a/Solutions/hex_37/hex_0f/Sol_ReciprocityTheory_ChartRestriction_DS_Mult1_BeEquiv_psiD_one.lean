-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv.psiD_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:29:20.133833+00:00
-- url     : https://prove2.me/submissions/2ea1ff1f-e1f6-4361-9708-7bca6bb3088e

import Definitions.hex_c0.hex_2b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBeEquivA
import Definitions.hex_80.hex_41.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBeEquivB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv
theorem _root_.solution (D : RealPlaceData k r Wp Wp) (hF : BEFacts D) (hN1 : (1 : Mat k r) ∈ Nset k r) :
    psiD D 1 = 1 := by
  have h := hF.pmul 1 hN1 1 hN1
  rw [mul_one] at h
  have hne : psiD D 1 ≠ 0 := by unfold psiD psi; exact Complex.exp_ne_zero _
  have h2 : psiD D 1 * (psiD D 1 - 1) = 0 := by rw [mul_sub, ← h]; ring
  rcases mul_eq_zero.mp h2 with h0 | h0
  · exact absurd h0 hne
  · exact sub_eq_zero.mp h0
end ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv
