-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_eval_eq_sum_mon_30970fe59863
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:14:09.174019+00:00
-- url     : https://prove2.me/submissions/9c7629a6-eb79-482c-8519-0237ca0de7b8

import Mathlib
import Definitions.hex_60.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAvoidFormFinite
import Definitions.hex_aa.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFibreRepresentatives
import Definitions.hex_ce.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PAvoidFormFinite
import Theorems.hex_0b.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_bdeg_of_mem_c22ab9a614b1
import Theorems.hex_0b.hex_31.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_eval_eq_sum_support_a8e7366a1158

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.AvoidFormFinite
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.AvoidFormFinite
theorem _root_.solution {h : MRingOver ℂ ι} {D : K → ℕ} (hh : IsMultiHomog h D) (z : (Σ k, ι k) → ℂ) :
    eval z h = ∑ ν : Mon (ι := ι) D, coeff ν.1 h * eval z (monomial ν.1 1) := by
  classical
  rw [eval_eq_sum_support, ← Finset.sum_subtype (mon_finite D).toFinset (fun x => Set.Finite.mem_toFinset _)
    (fun ν => coeff ν h * eval z (monomial ν 1))]
  apply Finset.sum_subset
  · intro ν hν
    rw [Set.Finite.mem_toFinset]
    exact bdeg_of_mem hh hν
  · intro ν _ hν
    rw [mem_support_iff, not_not] at hν
    rw [hν, zero_mul]
end GroundTheory.Heights₂.Heights.HilbertSamuel.AvoidFormFinite
