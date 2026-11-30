-- Prove2me | Definitions.hex_1a.hex_cf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPLocPf
-- name    : Development_EtaleCohomology_CohomologicalPurity_LeafPLocPf
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T20:03:15.07273+00:00
-- url     : https://prove2.me/theorems/1acf5a1d-6844-5f96-84a9-3d2ae85bed70
-- title:
--   Leaf PLoc Pf
-- statement:
--   Definitions and structural lemmas for Leaf PLoc Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPLocPf.lean

import Definitions.hex_72.hex_3e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWCovPfB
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
namespace LateralTheory.CohomologicalPurity.Thom.ExcP.Chart
section gen
variable {C : Type*} [Category C] {S : Type*} [Ring S] {F G : Cᵒᵖ ⥤ ModuleCat.{1} S} (φ : F ⟶ G) {X : C}
end gen
end LateralTheory.CohomologicalPurity.Thom.ExcP.Chart


