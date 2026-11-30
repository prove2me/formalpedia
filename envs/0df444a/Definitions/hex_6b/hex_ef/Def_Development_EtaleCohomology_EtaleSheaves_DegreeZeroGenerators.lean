-- Prove2me | Definitions.hex_6b.hex_ef.Def_Development_EtaleCohomology_EtaleSheaves_DegreeZeroGenerators
-- name    : Development_EtaleCohomology_EtaleSheaves_DegreeZeroGenerators
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T19:57:39.843135+00:00
-- url     : https://prove2.me/theorems/6befbc60-fb88-5b73-90d5-e44708d6bb6d
-- title:
--   Degree Zero Generators
-- statement:
--   Definitions and structural lemmas for Degree Zero Generators, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DegreeZeroGenerators.lean

import Definitions.hex_ec.hex_16.Def_Development_EtaleCohomology_EtaleSheaves_ZeroSheafMaps_EtaleSheafMapZeroOfLocallyZeroOnFreeSheafGenerat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
namespace LateralTheory.E.DegreeZeroGenerators
open LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut LateralTheory.E.LeafShMapZeroPf LateralTheory.E.LeafShMapZeroPf.Gen
abbrev Rq (q : ℕ) := ULift.{1} (ZMod q)
abbrev Gq (q : ℕ) : Type 0 ⥤ ModuleCat.{1} (Rq q) := uliftFunctor.{1, 0} ⋙ ModuleCat.free (Rq q)
abbrev P0 (B : Scheme.{0}) (q : ℕ) (U : B.Etale) : B.Etaleᵒᵖ ⥤ ModuleCat.{1} (Rq q) :=
  ((Functor.whiskeringRight B.Etaleᵒᵖ (Type 0) (ModuleCat.{1} (Rq q))).obj (Gq q)).obj (yoneda.obj U)
def gen {B : Scheme.{0}} {q : ℕ} (U : B.Etale) : ((F0 B q).obj U).obj.obj (op U) :=
  (toSheafify (EtTop B) (P0 B q U)).app (op U) (ModuleCat.freeMk (ULift.up (𝟙 U)))
end LateralTheory.E.DegreeZeroGenerators


