-- Prove2me | Definitions.hex_3c.hex_81.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GFrameBC
-- name    : Development_WeilBound_CoreStatements_SesquilinearFractions_GFrameBC
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T11:02:37.134289+00:00
-- url     : https://prove2.me/theorems/3c81399a-9571-5338-b82e-bd34dd0c6051
-- title:
--   GFrame BC
-- statement:
--   Definitions and structural lemmas for GFrame BC, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GFrameBC.lean

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_07.hex_7b.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GBridge
import Definitions.hex_f3.hex_74.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GModel
import Definitions.hex_c4.hex_94.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_FrameBCLin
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
namespace PositivityTheory.Xgf.EigenspaceComposition
end PositivityTheory.Xgf.EigenspaceComposition
namespace PositivityTheory.Xgf
end PositivityTheory.Xgf


