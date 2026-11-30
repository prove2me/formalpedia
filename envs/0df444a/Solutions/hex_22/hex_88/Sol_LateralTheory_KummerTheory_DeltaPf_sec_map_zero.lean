-- Prove2me | solution 1 for LateralTheory.KummerTheory.DeltaPf.sec_map_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:28:29.109368+00:00
-- url     : https://prove2.me/submissions/050447b6-619c-4e19-8b90-e50ff2b9d8f2

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
import Definitions.hex_91.hex_18.Def_Development_EtaleCohomology_KummerTheory_DeltaPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.DeltaPf
open LateralTheory.KummerTheory LateralTheory.KummerTheory.ContCut
variable {R : Type} [CommRing R]
namespace LateralTheory.KummerTheory.DeltaPf
theorem _root_.solution {F G : Shv R} {U : Scheme.{0}} (x : Sec F U) : Sec.map (0 : F ⟶ G) x = 0 := rfl
end LateralTheory.KummerTheory.DeltaPf
