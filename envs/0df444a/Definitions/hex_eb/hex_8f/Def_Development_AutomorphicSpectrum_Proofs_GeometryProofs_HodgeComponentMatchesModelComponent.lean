-- Prove2me | Definitions.hex_eb.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeComponentMatchesModelComponent
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeComponentMatchesModelComponent
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T14:17:12.095236+00:00
-- url     : https://prove2.me/theorems/eb8f9236-12ba-5641-88c3-d5cf5cd598d5
-- title:
--   Hodge Component Matches Model Component
-- statement:
--   Definitions and structural lemmas for Hodge Component Matches Model Component, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeComponentMatchesModelComponent.lean

import Mathlib
import Definitions.hex_3b.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsPullWedge
import Definitions.hex_a7.hex_43.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCompCompareFlag
import Definitions.hex_ec.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GenericPointFieldIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Flat.CptIn
end GlobalTheory.CompanionTheory.Ar.Flat.CptIn


