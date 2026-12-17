-- Prove2me | Definitions.hex_4b.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestResultOfPoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestResultOfPoint
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:40:19.274614+00:00
-- url     : https://prove2.me/theorems/4b4a32ec-709f-578e-906b-34710bfba71f
-- title:
--   Test Result Of Point
-- statement:
--   Definitions and structural lemmas for Test Result Of Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TestResultOfPoint.lean

import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_50.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagFramePrimeTangentCompat
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IoOfLeOneIff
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
open GlobalTheory GlobalTheory.ArInt GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.Mean4O GlobalTheory.LineNorm GlobalTheory.CoverNorm GlobalTheory.VertForm
open GlobalTheory.HtGen GlobalTheory.TrivFlag GlobalTheory.WholeFlag
open Formalism.MainNotions.DIV.Cons (intO)
open MonObj
open scoped TensorProduct NNReal
namespace GlobalTheory.HalfGeo
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LineNorm.Chart GlobalTheory.LieMet
end GlobalTheory.HalfGeo


