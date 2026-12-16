-- Prove2me | Definitions.hex_bf.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericRelationUnitSymmetric
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericRelationUnitSymmetric
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:23:49.961591+00:00
-- url     : https://prove2.me/theorems/bfa1d9fb-30d0-5aaf-a5f6-170387e13ac4
-- title:
--   Generic Relation Unit Symmetric
-- statement:
--   Definitions and structural lemmas for Generic Relation Unit Symmetric, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericRelationUnitSymmetric.lean

import Mathlib
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts
open GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.GalCarry
namespace GlobalTheory.ShFam.GalCarry.LocCarry
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}
end GlobalTheory.ShFam.GalCarry.LocCarry
namespace GlobalTheory.ShFam.GalCarry.Tw
open GlobalTheory.ShFam.GalCarry.LocCarry
end GlobalTheory.ShFam.GalCarry.Tw


