-- Prove2me | solution 1 for PositivityTheory.RgHe3.CompactOperatorsAlt.qf_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:14:37.030135+00:00
-- url     : https://prove2.me/submissions/6fe3b104-7e6b-40fb-b8d5-256148f6cb74

import Definitions.hex_15.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Descent
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Definitions.hex_4d.hex_4d.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_CasimirCommutation_CommCasimirCasimirK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Module.End
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS
open PositivityTheory.RgHe3.CompactOperatorsAlt
variable {n : ℕ} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
namespace PositivityTheory.RgHe3.CompactOperatorsAlt
theorem _root_.solution (E : Fin n → Fin n → Module.End ℂ M) (μ : Fin n → ℝ) (x : M) :
    qf E μ x = RCLike.re (Bq E μ x x) := by
  simp only [qf, Bq, Lop, map_sum, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
    inner_self_eq_norm_sq]
end PositivityTheory.RgHe3.CompactOperatorsAlt
