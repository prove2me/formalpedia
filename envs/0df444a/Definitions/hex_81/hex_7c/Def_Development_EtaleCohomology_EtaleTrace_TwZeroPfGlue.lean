-- Prove2me | Definitions.hex_81.hex_7c.Def_Development_EtaleCohomology_EtaleTrace_TwZeroPfGlue
-- name    : Development_EtaleCohomology_EtaleTrace_TwZeroPfGlue
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T10:40:13.413154+00:00
-- url     : https://prove2.me/theorems/817c2fc4-83ff-5077-af89-08cd50085bc1
-- title:
--   Tw Zero Pf Glue
-- statement:
--   Definitions and structural lemmas for Tw Zero Pf Glue, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/TwZeroPfGlue.lean

import Definitions.hex_63.hex_77.Def_Development_EtaleCohomology_EtaleTrace_TorsionH0PointOfLocalTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC Opposite
namespace LateralTheory.EtaleTrace
def PrimLoc : Prop := ∀ (q : ℕ) [NeZero q] (U : Scheme.{0}) (ζ ξ : Prim q Γ(U, ⊤)),
  Loc U fun V g => ∃ a : (ZMod q)ˣ, (ξ.map g.appTop.hom).1 = (ζ.map g.appTop.hom).1 ^ (a : ZMod q).val
end LateralTheory.EtaleTrace


