-- Prove2me | Definitions.hex_23.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartResult
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartResult
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:21:41.721568+00:00
-- url     : https://prove2.me/theorems/235bd9a8-210b-5c0e-86e3-55d8572ed69f
-- title:
--   Chart Result
-- statement:
--   Definitions and structural lemmas for Chart Result, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartResult.lean

import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_50.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagFrameCoverTangentCompat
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
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.Mean4O GlobalTheory.LineNorm GlobalTheory.CoverNorm GlobalTheory.HtGen GlobalTheory.TrivFlag GlobalTheory.WholeFlag
open Formalism.MainNotions.DIV.Cons (intO)
open MonObj
open scoped TensorProduct NNReal
attribute [local instance] Over.cartesianMonoidalCategory
end


