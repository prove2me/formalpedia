-- Prove2me | Definitions.hex_30.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentOfChartFrame
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentOfChartFrame
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:57:36.026146+00:00
-- url     : https://prove2.me/theorems/30f5be38-1c66-5114-9c53-925cbada1ec1
-- title:
--   Tangent Of Chart Frame
-- statement:
--   Definitions and structural lemmas for Tangent Of Chart Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentOfChartFrame.lean

import Mathlib
import Definitions.hex_63.hex_94.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GrNormCompCast
import Definitions.hex_8c.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsNatDiagIffIsDiagProperPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.QCoh GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ChainPts
open Formalism.MainNotions.DIV.Cons (intO)
namespace GlobalTheory.ChainPts.FrameTan
end GlobalTheory.ChainPts.FrameTan


