-- Prove2me | Definitions.hex_72.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentSheafLocalModelBundle
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentSheafLocalModelBundle
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-17T22:35:46.480676+00:00
-- url     : https://prove2.me/theorems/72473635-451e-52d0-b303-6f4bbfdcdc9c
-- title:
--   Tangent Sheaf Local Model Bundle
-- statement:
--   Definitions and structural lemmas for Tangent Sheaf Local Model Bundle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentSheafLocalModelBundle.lean

import Mathlib
import Definitions.hex_a4.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenImmersionChart
import Definitions.hex_2a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentSectionsFormFrameStatement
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
namespace GlobalTheory.TanSec
end GlobalTheory.TanSec


