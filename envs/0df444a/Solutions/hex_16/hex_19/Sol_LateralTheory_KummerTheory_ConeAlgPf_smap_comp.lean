-- Prove2me | solution 1 for LateralTheory.KummerTheory.ConeAlgPf.smap_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:28:09.203898+00:00
-- url     : https://prove2.me/submissions/839db22c-d0b0-46d4-8b2e-4933ba8618ea

import Definitions.hex_9a.hex_cf.Def_Development_EtaleCohomology_KummerTheory_FinalTheorems
import Definitions.hex_a3.hex_52.Def_Development_EtaleCohomology_KummerTheory_ConeAlgPf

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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.ConeAlgPf
open LateralTheory.KummerTheory.LHCut
variable {Λ : Type} [CommRing Λ]
namespace LateralTheory.KummerTheory.ConeAlgPf
theorem _root_.solution {F G H : Shv Λ} (φ : F ⟶ G) (ψ : G ⟶ H) {U : Scheme.{0}} (a : Sec F U) :
    Sec.map ψ (Sec.map φ a) = Sec.map (φ ≫ ψ) a := rfl
end LateralTheory.KummerTheory.ConeAlgPf
