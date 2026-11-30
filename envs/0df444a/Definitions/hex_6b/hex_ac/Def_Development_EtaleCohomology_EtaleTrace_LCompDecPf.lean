-- Prove2me | Definitions.hex_6b.hex_ac.Def_Development_EtaleCohomology_EtaleTrace_LCompDecPf
-- name    : Development_EtaleCohomology_EtaleTrace_LCompDecPf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:22:10.416385+00:00
-- url     : https://prove2.me/theorems/6bac05d1-4324-520b-ba0e-5af5e976aa44
-- title:
--   LComp Dec Pf
-- statement:
--   Definitions and structural lemmas for LComp Dec Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LCompDecPf.lean

import Definitions.hex_70.hex_a1.Def_Development_EtaleCohomology_EtaleTrace_LadicH0LocallyConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
namespace LateralTheory.EtaleTrace
def LCompInt : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (d : ℕ) {X : Scheme.{0}} (p : X ⟶ S k), SP d p →
  ConnectedSpace X → IsIntegral X
end LateralTheory.EtaleTrace


