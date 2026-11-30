-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.generators_satisfy_gl_relations
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T06:15:57.355777+00:00
-- url     : https://prove2.me/submissions/da8f420f-0a07-40b8-bbe7-016cec39e144

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution {k V P R : Type*} [CommRing k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
    (S : HidaSetting k V P R) : GlRel S.EW := by
  intro a b c d
  ext u
  have h := congrArg (fun T : Module.End k V => T (u : V)) (S.comm (Sum.inr a) (Sum.inr b) (Sum.inr c) (Sum.inr d))
  simp only [Sum.inr.injEq] at h
  have e1 : (((S.EW a b * S.EW c d - S.EW c d * S.EW a b) u : S.W) : V) =
      (S.E (Sum.inr a) (Sum.inr b) * S.E (Sum.inr c) (Sum.inr d) - S.E (Sum.inr c) (Sum.inr d) * S.E (Sum.inr a) (Sum.inr b)) (u : V) := rfl
  rw [e1, h]
  by_cases h1 : b = c <;> by_cases h2 : d = a <;> simp [h1, h2, HidaSetting.EW]
end Formalism.CohomologicalDescent.Symmetrization
