-- Prove2me | Definitions.hex_e3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedGenericRelationDegrees
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedGenericRelationDegrees
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:24:00.875622+00:00
-- url     : https://prove2.me/theorems/e38b590f-44bf-5d64-a3a5-dfd33f79d487
-- title:
--   Twisted Generic Relation Degrees
-- statement:
--   Definitions and structural lemmas for Twisted Generic Relation Degrees, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedGenericRelationDegrees.lean

import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.GalCarry
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ShFam.GalCarry
open GlobalTheory.ShFam GlobalTheory.GradedNorm GlobalTheory.ProjVar.Var
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}
end GlobalTheory.ShFam.GalCarry
namespace GlobalTheory.ShFam.GalCarry
open GlobalTheory.ShFam GlobalTheory.GradedNorm GlobalTheory.ProjVar.Var
end GlobalTheory.ShFam.GalCarry


