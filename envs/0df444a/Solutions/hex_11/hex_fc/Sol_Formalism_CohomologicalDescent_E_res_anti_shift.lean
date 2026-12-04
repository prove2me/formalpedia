-- Prove2me | solution 1 for Formalism.CohomologicalDescent.E.res_anti_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:44:59.207618+00:00
-- url     : https://prove2.me/submissions/2dc8052e-c07a-4926-b330-411ed02db0af

import Definitions.hex_77.hex_87.Def_Formalism_PieriBlockIdeals_StatementE
import Definitions.hex_42.hex_86.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_WeightBounds
import Definitions.hex_0f.hex_ad.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LargeParameterEstimates
import Definitions.hex_11.hex_cf.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_CorollaryOfParamsSevenLinkageAlt
import Definitions.hex_1d.hex_01.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_AuxStatement14
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_ca.hex_06.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ProdInitialMinorsMemDetSpan
import Definitions.hex_14.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RecursionInclusionExceptional

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct MvPolynomial
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.E
open Formalism.UG Formalism.RankGapBounds.FormsTensorLocalization Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.LD Formalism.CohomologicalDescent.UnitNormBounds Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds
namespace Formalism.CohomologicalDescent.E
theorem _root_.solution {N a : ℕ} {lam : ℕ → ℕ} (h : Antitone (res N lam)) :
    Antitone (res (N - a) (fun i => lam (a + i))) := by
  intro i j hij
  have hi : a + i.val < N := by have := i.isLt; omega
  have hj : a + j.val < N := by have := j.isLt; omega
  have hle : (⟨a + i.val, hi⟩ : Fin N) ≤ ⟨a + j.val, hj⟩ := by
    rw [Fin.mk_le_mk]
    have := Fin.le_iff_val_le_val.mp hij
    omega
  exact h hle
end Formalism.CohomologicalDescent.E
