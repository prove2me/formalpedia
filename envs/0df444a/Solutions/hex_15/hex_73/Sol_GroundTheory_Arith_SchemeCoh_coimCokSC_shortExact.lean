-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.coimCokSC_shortExact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:22:04.709332+00:00
-- url     : https://prove2.me/submissions/b888fb88-58cf-40f9-9db2-2b3d6007eb2a

import Mathlib
import Definitions.hex_e1.hex_65.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SupportMore
import Definitions.hex_dd.hex_df.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CokernelCoherent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {C : Type*} [Category C] [Abelian C] {P Q : C} (α : P ⟶ Q)
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution : (coimCokSC α).ShortExact :=
  ShortComplex.ShortExact.mk' ((coimCokSC α).exact_of_g_is_cokernel (coimCokIsColimit α))
    (inferInstanceAs (Mono (Abelian.factorThruCoimage α))) (inferInstanceAs (Epi (cokernel.π α)))
end GroundTheory.Arith.SchemeCoh
