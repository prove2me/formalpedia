-- Prove2me | Definitions.hex_f7.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalFlagPointTangentDualNumberStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalFlagPointTangentDualNumberStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:53:13.30303+00:00
-- url     : https://prove2.me/theorems/f78c8581-fc0b-5f75-8433-cae751dc9763
-- title:
--   Toroidal Flag Point Tangent Dual Number Statement
-- statement:
--   Definitions and structural lemmas for Toroidal Flag Point Tangent Dual Number Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToroidalFlagPointTangentDualNumberStatement.lean

import Mathlib
import Definitions.hex_b4.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepLatZero
import Definitions.hex_47.hex_03.Def_Formalism_LocalToGlobal_ProjectiveLattices_SatLeaves
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.ShFam.Pad AlgebraicGeometry CategoryTheory
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor MonObj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.EigLetters
section Alg
variable {Gp Ω R Ix : Type} [CommGroup Gp] [Field Ω] [CommRing R] [Fintype Ix] [DecidableEq Ix]
variable (sm : Ω → Gp →* Gp) (ρ : R → Gp →* Gp)
end Alg
section Letters
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (Dw : Datum H)
end Letters
end GlobalTheory.EigLetters
end


