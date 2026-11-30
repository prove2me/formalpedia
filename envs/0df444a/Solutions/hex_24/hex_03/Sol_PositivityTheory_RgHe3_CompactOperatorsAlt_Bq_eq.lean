-- Prove2me | solution 1 for PositivityTheory.RgHe3.CompactOperatorsAlt.Bq_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:00:02.036011+00:00
-- url     : https://prove2.me/submissions/dcdb3f6a-c906-450b-97ce-ce52b1bffdf0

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
theorem _root_.solution (ε : Fin n → Bool) {E : Fin n → Fin n → Module.End ℂ M} (hU : IsInfUnitary ε E) (μ : Fin n → ℝ) (y z : M) :
    Bq E μ y z = ⟪y, Qop ε E μ z⟫_ℂ := by
  simp only [Bq, Qop, inner_sum, LinearMap.sum_apply, Module.End.mul_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  generalize Lop E μ a b z = w
  simp only [Lop, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, inner_sub_left,
    inner_sub_right, inner_smul_left, inner_smul_right, hU a b y w]
  split_ifs <;> simp
end PositivityTheory.RgHe3.CompactOperatorsAlt
