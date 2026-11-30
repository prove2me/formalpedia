-- Prove2me | solution 1 for Formalism.MainNotions.J.log_absNorm_Iu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:52:13.097434+00:00
-- url     : https://prove2.me/submissions/40cf0f0e-be13-4c7f-8f12-4656112475e0

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_d0.hex_be.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DualPl
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Pointwise
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.HN
namespace Formalism.MainNotions.J
theorem _root_.solution (D : D7) (L : SizeData₂ D) (u : D.what₂.Word) :
    Real.log ((FractionalIdeal.absNorm (DV.Iu D L u) : ℚ) : ℝ) =
      -∑ w ∈ L.supp, (⌊DV.ur D w (L.sg u w)⌋ : ℝ) * Real.log (Ideal.absNorm (D.plEq w).asIdeal : ℝ) := by
  unfold DV.Iu
  rw [map_prod]
  push_cast
  rw [Real.log_prod]
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_zpow₀, FractionalIdeal.coeIdeal_absNorm]
    push_cast
    rw [Real.log_zpow]
    push_cast
    ring
  · intro w _
    rw [map_zpow₀, FractionalIdeal.coeIdeal_absNorm]
    push_cast
    apply zpow_ne_zero
    have : Ideal.absNorm (D.plEq w).asIdeal ≠ 0 :=
      fun h => (D.plEq w).ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast this
end Formalism.MainNotions.J
