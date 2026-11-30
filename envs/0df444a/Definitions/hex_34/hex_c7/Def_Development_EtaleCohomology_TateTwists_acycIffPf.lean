-- Prove2me | Definitions.hex_34.hex_c7.Def_Development_EtaleCohomology_TateTwists_acycIffPf
-- name    : Development_EtaleCohomology_TateTwists_acycIffPf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T21:28:47.749582+00:00
-- url     : https://prove2.me/theorems/34c79253-6528-5f09-bc49-0af6eaa76d1a
-- title:
--   acyc Iff Pf
-- statement:
--   Definitions and structural lemmas for acyc Iff Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/acycIffPf.lean

import Definitions.hex_20.hex_55.Def_Development_EtaleCohomology_TateTwists_acycPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
namespace LateralTheory.EtaleFoundations.acycIffPf
variable {R : Type} [CommRing R]
abbrev ev (U : Scheme.{0}) : Shv R ⥤ ModuleCat.{1} (ULift.{1} R) :=
  sheafToPresheaf Scheme.etaleTopology.{0} (ModuleCat.{1} (ULift.{1} R)) ⋙ (evaluation _ _).obj (op U)
end LateralTheory.EtaleFoundations.acycIffPf


