-- Prove2me | Definitions.hex_d6.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LocalSlices_LocSliceOf
-- name    : Development_EtaleCohomology_EtaleSheaves_LocalSlices_LocSliceOf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T19:40:47.483445+00:00
-- url     : https://prove2.me/theorems/d6eae193-e11b-5e92-b1fb-27b58d5f0f9a
-- title:
--   Loc Slice Of
-- statement:
--   Definitions and structural lemmas for Loc Slice Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocalSlices/LocSliceOf.lean

import Definitions.hex_2a.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_LocalSlices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 HomologicalComplex
namespace LateralTheory.E.LocSlicePf
def PullMono : Prop := ∀ (R : Type) [CommRing R] (X : Scheme.{0}),
  ((Over.forget X).sheafPullback (ModuleCat.{1} (ULift.{1} R)) (Scheme.etaleTopology.{0}.over X)
    Scheme.etaleTopology.{0}).PreservesMonomorphisms
end LateralTheory.E.LocSlicePf


