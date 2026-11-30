-- Prove2me | Definitions.hex_e4.hex_e1.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GramDetNeZeroLocalBasisCofinite
-- name    : Development_WeilBound_CoreStatements_SesquilinearFractions_GramDetNeZeroLocalBasisCofinite
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T10:17:14.874315+00:00
-- url     : https://prove2.me/theorems/e4e1ae44-7e8c-53a5-8a36-6dbad469369a
-- title:
--   Gram Det Ne Zero Local Basis Cofinite
-- statement:
--   Definitions and structural lemmas for Gram Det Ne Zero Local Basis Cofinite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GramDetNeZeroLocalBasisCofinite.lean

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_28.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SesqSesquilinearSkewHermitianStatement
import Definitions.hex_ac.hex_11.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SesqUnimodularDualStatement
import Definitions.hex_e0.hex_b4.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_DTrans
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
namespace PositivityTheory.Xgf
end PositivityTheory.Xgf


