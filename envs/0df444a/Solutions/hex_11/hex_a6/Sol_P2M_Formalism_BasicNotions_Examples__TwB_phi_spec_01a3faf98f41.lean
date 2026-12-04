-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__TwB_phi_spec_01a3faf98f41
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:32:39.359828+00:00
-- url     : https://prove2.me/submissions/2b6877e0-ab83-43d7-92d9-53262773e5b6

import Definitions.hex_e5.hex_49.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TwCore
import Definitions.hex_d9.hex_ce.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UrPkgNonempty
import Definitions.hex_0a.hex_e8.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocH
import Definitions.hex_09.hex_b7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocI
import Theorems.hex_ae.hex_15.Thm_P2M_Formalism_BasicNotions_Examples__LB_exists_embAt_8f0e67d1d296


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open NumberField IsDedekindDomain IsLocalRing Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc LB
open Formalism.BasicNotions.Examples₂.TwB
variable (F : Type) [Field F] [NumberField F]
namespace Formalism.BasicNotions.Examples₂.TwB
theorem _root_.solution (i : TwT F) (x : 𝓞 F) : x ∈ i.2.1.asIdeal ↔ ‖phi F i (x : F)‖ < 1 := by
  exact (exists_embAt i.2.1 i.2.2).choose_spec x
end Formalism.BasicNotions.Examples₂.TwB
