-- Prove2me | solution 1 for Formalism.L2.DIV.tauLL_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:21:48.658907+00:00
-- url     : https://prove2.me/submissions/d07a8e05-2c62-4fd3-a558-947959fca26f

import Mathlib
import Definitions.hex_5e.hex_24.Def_Formalism_LocalToGlobal_UnitaryNorms_AdjoinCycZeta
import Definitions.hex_98.hex_56.Def_Formalism_LocalToGlobal_UnitaryNorms_IotaABijective
import Definitions.hex_23.hex_3c.Def_Formalism_QuotientMetricDivisors_RatHermLcvTwist
import Definitions.hex_fa.hex_ad.Def_Formalism_LocalToGlobal_Divisibility_ConjugationAtDistinguishedPlace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.L2.Host Formalism.DivisionValues
namespace Formalism.L2.DIV
theorem _root_.solution {L LL : Fld} [Normal ℚ LL] (h : L ≤ LL) (s : L →ₐ[ℚ] Qb) (x : L) :
    ((tauLL h s x : LL) : Qb) = s x := by
  have h1 : algebraMap LL Qb ((s.liftNormal Qb).restrictNormal LL (inclusion h x)) =
      (s.liftNormal Qb) (algebraMap LL Qb (inclusion h x)) := by
    first
    | exact AlgHom.restrictNormal_commutes _ _ _
    | exact AlgHom.restrictNormal_commutes _ _
  have h2 : (s.liftNormal Qb) (algebraMap L Qb x) = algebraMap Qb Qb (s x) := by
    first
    | exact AlgHom.liftNormal_commutes _ _ _
    | exact AlgHom.liftNormal_commutes _ _
  exact h1.trans h2
end Formalism.L2.DIV
