-- Prove2me | Definitions.hex_49.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualFrameCoefficients
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualFrameCoefficients
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:10:22.297284+00:00
-- url     : https://prove2.me/theorems/49411b08-eec8-5b3f-8e8e-46a05c0cfa0c
-- title:
--   Exists Dual Frame Coefficients
-- statement:
--   Definitions and structural lemmas for Exists Dual Frame Coefficients, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDualFrameCoefficients.lean

import Mathlib
import Definitions.hex_a4.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenImmersionChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open Formalism.MainNotions.DIV.Cons (intO)
set_option autoImplicit false
namespace GlobalTheory.VB
open GlobalTheory.Twist (resM resM_self)
end GlobalTheory.VB
namespace GlobalTheory.ChainPts
end GlobalTheory.ChainPts


