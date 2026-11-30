-- Prove2me | Definitions.hex_db.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JointCondIffRhoOfGoodPoint
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_JointCondIffRhoOfGoodPoint
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T20:21:52.835083+00:00
-- url     : https://prove2.me/theorems/dbcb193c-c562-4df5-a716-8b4380ac7863
-- title:
--   Joint Cond Iff Rho Of Good Point
-- statement:
--   Definitions and structural lemmas for Joint Cond Iff Rho Of Good Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/JointCondIffRhoOfGoodPoint.lean

import Mathlib
import Definitions.hex_da.hex_20.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ResidualIrreducibleOfTheorem
import Definitions.hex_4f.hex_b3.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_FrobeniusRankParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ParamRepCompare
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory.IndefiniteRowSideFullHecke.FrobeniusTwistedRepresentations
open scoped Pointwise
section Inertia
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
end Inertia
section Clauses
variable (D : D7)
end Clauses
end GlobalTheory.ParamRepCompare
end


