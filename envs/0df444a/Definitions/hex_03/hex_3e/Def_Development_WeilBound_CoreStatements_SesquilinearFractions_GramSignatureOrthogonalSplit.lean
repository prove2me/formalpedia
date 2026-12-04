-- Prove2me | Definitions.hex_03.hex_3e.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GramSignatureOrthogonalSplit
-- name    : Development_WeilBound_CoreStatements_SesquilinearFractions_GramSignatureOrthogonalSplit
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T02:03:10.610356+00:00
-- url     : https://prove2.me/theorems/033efe7c-ecd3-5d73-a8d8-84a48d5bac61
-- title:
--   Gram Signature Orthogonal Split
-- statement:
--   Definitions and structural lemmas for Gram Signature Orthogonal Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GramSignatureOrthogonalSplit.lean

import Definitions.hex_ff.hex_93.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_QReInr
import Definitions.hex_6b.hex_12.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_ImIMulDivSq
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


