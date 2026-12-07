-- Prove2me | solution 2 for GroundTheory.ProfCoh.mackeyCohomologyEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:44:02.244786+00:00
-- url     : https://prove2.me/submissions/f5f4dc6d-b82e-447a-9919-4b428f929dee

import Mathlib
import Definitions.hex_f3.hex_c9.Def_GroundTheory_ProfiniteCohomology_MackeyFormula
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_7c.hex_b2.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_InnerConj
import Definitions.hex_f9.hex_e3.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_HomApplyHomApplyEqOfCompEq
import Definitions.hex_01.hex_9b.Def_GroundTheory_ProfiniteCohomology_MackeyFormula_Cohomology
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
open CategoryTheory Limits
universe u
variable {k G H : Type u} [CommRing k] [Group G] [Group H]
variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  (V : OpenSubgroup G) (ι : H →ₜ* G) (N : Rep.{u} k (V : Subgroup G)) [IsDiscreteRep N]
theorem solution (n : ℕ)
    (c : cohomology (Rep.res ι.toMonoidHom (Rep.coind (V : Subgroup G).subtype N)) n)
    (d : MackeyDoubleCoset (V : Subgroup G) ι.toMonoidHom) :
    mackeyCohomologyEquiv V ι N n c d = (mackeyCohomologyMap V ι N d.out n).hom c := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
