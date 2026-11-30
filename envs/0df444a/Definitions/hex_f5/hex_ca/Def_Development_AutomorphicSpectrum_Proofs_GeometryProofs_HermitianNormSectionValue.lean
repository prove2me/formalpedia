-- Prove2me | Definitions.hex_f5.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HermitianNormSectionValue
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_HermitianNormSectionValue
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T09:16:50.90125+00:00
-- url     : https://prove2.me/theorems/f5ca7dbb-73aa-5fa0-97dd-510b6f0903ea
-- title:
--   Hermitian Norm Section Value
-- statement:
--   Definitions and structural lemmas for Hermitian Norm Section Value, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HermitianNormSectionValue.lean

import Mathlib
import Definitions.hex_3b.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsPullWedge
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
namespace GlobalTheory.CompanionTheory.Ar.Flat.EvalPt
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
end GlobalTheory.CompanionTheory.Ar.Flat.EvalPt


