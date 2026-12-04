-- Prove2me | solution 1 for GroundTheory.ProfCoh.finrank_unramifiedLevel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:31:27.660852+00:00
-- url     : https://prove2.me/submissions/f675177d-51b7-4df5-a69f-a241a492fbaf

import Mathlib
import Definitions.hex_e1.hex_ee.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FinrankLeNatCardGroupCohomologyTwoGalUnits
import Definitions.hex_77.hex_ec.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_BrauerInflation
import Definitions.hex_3b.hex_87.Def_GroundTheory_LocalFields_SeparableClosure
import Definitions.hex_a7.hex_cb.Def_GroundTheory_LocalFields_MaximalUnramified
import Definitions.hex_f2.hex_ca.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_InvariantDefs
import Theorems.hex_28.hex_7b.Thm_GroundTheory_LocalField_isUnramifiedSubextension_adjoin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory IntermediateField GroundTheory.LocalField ValuativeRel
variable (F Ω : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field Ω] [Algebra F Ω] [IsSepClosure F Ω]
namespace GroundTheory.ProfCoh
theorem _root_.solution (n : ℕ+) : Module.finrank F (unramifiedLevel F Ω n) = n :=
  (isUnramifiedSubextension_adjoin n.ne_zero (isPrimitiveRoot_unramifiedRoot F Ω n)).2
end GroundTheory.ProfCoh
