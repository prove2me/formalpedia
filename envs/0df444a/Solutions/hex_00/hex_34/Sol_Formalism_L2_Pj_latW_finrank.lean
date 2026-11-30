-- Prove2me | solution 1 for Formalism.L2.Pj.latW_finrank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:37:48.618074+00:00
-- url     : https://prove2.me/submissions/bb3342d1-480a-4c49-bf99-ad448c179929

import Mathlib
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_ee.hex_46.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EmbeddingTypes
import Definitions.hex_ba.hex_1f.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostRank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField Formalism.BasicNotions nonZeroDivisors
namespace Formalism.L2.Pj
theorem _root_.solution (D : D7) (j : ℕ) :
    Module.finrank (𝓞 D.host.E) (latW D j) = Module.finrank D.host.E (D.sp.W j).V := by
  rw [IsFractionRing.finrank_right_eq (R := 𝓞 D.host.E) (S := D.host.E) (N := (D.sp.W j).V)]
  exact (IsLocalizedModule.finrank_eq (p := (𝓞 D.host.E)⁰) (f := (latW D j).subtype) le_rfl).symm
end Formalism.L2.Pj
