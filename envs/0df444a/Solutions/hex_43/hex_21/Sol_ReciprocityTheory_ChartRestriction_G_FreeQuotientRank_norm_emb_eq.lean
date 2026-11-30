-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.FreeQuotientRank.norm_emb_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T13:07:31.50252+00:00
-- url     : https://prove2.me/submissions/284e8154-cc8a-4fc9-b9df-fd04d53638bc

import Definitions.hex_a7.hex_25.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_Rationality_GlobSt
import Definitions.hex_49.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_Hadamard
import Definitions.hex_68.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_Rationality_GlobQuotH
import Theorems.hex_8b.hex_19.Thm_ReciprocityTheory_ChartRestriction_G_FreeQuotientRank_unzero_toAdd_eq_log

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open NumberField IsDedekindDomain
variable {K : Type} [Field K] [NumberField K]
namespace ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    ‖FinitePlace.embedding v x‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ (-(ordAt v x)) := by
  have hv : v.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have h1 : Valued.v (FinitePlace.embedding v x) = v.valuation K x :=
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v x
  rw [FinitePlace.norm_def, h1, WithZeroMulInt.toNNReal_neg_apply _ hv, ordAt, neg_neg,
    unzero_toAdd_eq_log _ hv]
  push_cast
  rfl
end ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
