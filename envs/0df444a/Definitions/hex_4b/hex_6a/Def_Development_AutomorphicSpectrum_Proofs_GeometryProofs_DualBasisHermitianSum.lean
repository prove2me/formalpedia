-- Prove2me | Definitions.hex_4b.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualBasisHermitianSum
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualBasisHermitianSum
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T11:16:10.341566+00:00
-- url     : https://prove2.me/theorems/4b6a73fc-b566-59fa-8463-a903bbb427c8
-- title:
--   Dual Basis Hermitian Sum
-- statement:
--   Definitions and structural lemmas for Dual Basis Hermitian Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DualBasisHermitianSum.lean

import Mathlib
import Definitions.hex_d7.hex_ec.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCMFrame
import Definitions.hex_28.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SesqSesquilinearSkewHermitianStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CM GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
namespace GlobalTheory.CompanionTheory.Ar.Fl.KForm
section Embeddings
variable {E : Type} [Field E] [NumberField E]
end Embeddings
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
end GlobalTheory.CompanionTheory.Ar.Fl.KForm


