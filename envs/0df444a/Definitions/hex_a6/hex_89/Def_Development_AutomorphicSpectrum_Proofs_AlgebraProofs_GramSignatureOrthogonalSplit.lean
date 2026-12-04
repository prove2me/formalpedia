-- Prove2me | Definitions.hex_a6.hex_89.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GramSignatureOrthogonalSplit
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GramSignatureOrthogonalSplit
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T02:50:01.894859+00:00
-- url     : https://prove2.me/theorems/a689b820-f257-5df0-bdde-6ea8163c43ab
-- title:
--   Gram Signature Orthogonal Split
-- statement:
--   Definitions and structural lemmas for Gram Signature Orthogonal Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/GramSignatureOrthogonalSplit.lean

import Mathlib
import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_03.hex_3e.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GramSignatureOrthogonalSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder


