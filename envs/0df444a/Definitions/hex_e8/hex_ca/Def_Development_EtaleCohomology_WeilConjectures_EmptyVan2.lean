-- Prove2me | Definitions.hex_e8.hex_ca.Def_Development_EtaleCohomology_WeilConjectures_EmptyVan2
-- name    : Development_EtaleCohomology_WeilConjectures_EmptyVan2
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T19:30:20.249146+00:00
-- url     : https://prove2.me/theorems/e8ca0f85-e0c4-52ac-8fe2-dcba6b9fe9ca
-- title:
--   Empty Van2
-- statement:
--   Definitions and structural lemmas for Empty Van2, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/EmptyVan2.lean

import Definitions.hex_0c.hex_1c.Def_Development_EtaleCohomology_WeilConjectures_PurityCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
namespace LateralTheory.EWeil.EmptyVan₂
instance isEmpty_bot : IsEmpty (⊥_ Scheme.{0}) := by
  infer_instance
end LateralTheory.EWeil.EmptyVan₂


