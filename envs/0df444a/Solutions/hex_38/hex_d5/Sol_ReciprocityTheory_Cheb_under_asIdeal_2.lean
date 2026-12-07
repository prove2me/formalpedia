-- Prove2me | solution 2 for ReciprocityTheory.Cheb.under_asIdeal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:35:50.225251+00:00
-- url     : https://prove2.me/submissions/3d29a534-63ca-45e6-abc4-b06a9babbd10

import Definitions.hex_ad.hex_26.Def_ReciprocityTheory_Chebotarev_NZIdeal
import Definitions.hex_e7.hex_44.Def_ReciprocityTheory_Chebotarev_SplitDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Filter Topology
open ReciprocityTheory ReciprocityTheory.Cheb
theorem solution {E E' : Type} [Field E] [NumberField E] [Field E'] [NumberField E'] [Algebra E E']
    (P : Prm E') : (under (E := E) P).asIdeal = P.asIdeal.under (𝓞 E) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
