-- Prove2me | Definitions.hex_eb.hex_40.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_DivMemLineLat
-- name    : Development_AutomorphicSpectrum_Statements_GeometryStatements_DivMemLineLat
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T10:33:01.299991+00:00
-- url     : https://prove2.me/theorems/eb40556e-e7d2-4096-9ad6-2b1d71a3cefd
-- title:
--   Div Mem Line Lat
-- statement:
--   Definitions and structural lemmas for Div Mem Line Lat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Statements/GeometryStatements/DivMemLineLat.lean

import Mathlib
import Definitions.hex_9c.hex_3d.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CompactConjugacyDomainLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
namespace GlobalTheory.CompanionTheory.Ar.Flat.CptInputs
end GlobalTheory.CompanionTheory.Ar.Flat.CptInputs


