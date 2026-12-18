-- Prove2me | Definitions.hex_f6.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericIsoTriangularLineClasses
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericIsoTriangularLineClasses
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:32:03.586481+00:00
-- url     : https://prove2.me/theorems/f66fb625-2666-5286-a9eb-6d39f40a0475
-- title:
--   Generic Iso Triangular Line Classes
-- statement:
--   Definitions and structural lemmas for Generic Iso Triangular Line Classes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericIsoTriangularLineClasses.lean

import Mathlib
import Definitions.hex_6b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTriSelf
import Definitions.hex_3f.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierDivisorClassEqOfLocalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.Vert GlobalTheory.TriFrame GlobalTheory.FlagCell
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO SCF)
namespace GlobalTheory.GenDivRatio
end GlobalTheory.GenDivRatio


