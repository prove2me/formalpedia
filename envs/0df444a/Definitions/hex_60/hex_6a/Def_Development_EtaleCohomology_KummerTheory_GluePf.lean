-- Prove2me | Definitions.hex_60.hex_6a.Def_Development_EtaleCohomology_KummerTheory_GluePf
-- name    : Development_EtaleCohomology_KummerTheory_GluePf
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T19:20:50.606715+00:00
-- url     : https://prove2.me/theorems/606a0d35-908a-58b7-b8f3-a92475e87602
-- title:
--   Glue Pf
-- statement:
--   Definitions and structural lemmas for Glue Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/GluePf.lean

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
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
namespace LateralTheory.KummerTheory.GluePf
def pc (U V : Scheme.{0}) : Bool → Scheme.{0} := fun b => Bool.rec V U b
def pm {U V X : Scheme.{0}} (f : U ⟶ X) (g : V ⟶ X) : ∀ b : Bool, pc U V b ⟶ X :=
  fun b => Bool.rec (motive := fun b => pc U V b ⟶ X) g f b
end LateralTheory.KummerTheory.GluePf


