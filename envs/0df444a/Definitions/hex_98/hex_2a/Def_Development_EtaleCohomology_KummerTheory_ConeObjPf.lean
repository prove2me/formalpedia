-- Prove2me | Definitions.hex_98.hex_2a.Def_Development_EtaleCohomology_KummerTheory_ConeObjPf
-- name    : Development_EtaleCohomology_KummerTheory_ConeObjPf
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T19:23:22.342403+00:00
-- url     : https://prove2.me/theorems/982a2733-7203-45f9-9088-c45ab470d203
-- title:
--   Cone Obj Pf
-- statement:
--   Definitions and structural lemmas for Cone Obj Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ConeObjPf.lean

import Definitions.hex_9a.hex_cf.Def_Development_EtaleCohomology_KummerTheory_FinalTheorems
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
namespace LateralTheory.KummerTheory.LHCut
def prodSec {Λ : Type} [CommRing Λ] {S : Scheme.{0}} {ι : Type 1} (G : ι → SlShv Λ S) (U : Over S) :
    (∏ᶜ G).obj.obj (op U) →ₗ[ULift.{1} Λ] (∀ i, (G i).obj.obj (op U)) :=
  LinearMap.pi fun i => ((Pi.π G i).hom.app (op U)).hom
end LateralTheory.KummerTheory.LHCut


