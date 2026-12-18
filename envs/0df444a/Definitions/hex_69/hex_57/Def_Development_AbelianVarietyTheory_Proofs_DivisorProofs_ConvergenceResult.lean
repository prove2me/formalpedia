-- Prove2me | Definitions.hex_69.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvergenceResult
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvergenceResult
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-17T22:56:46.701364+00:00
-- url     : https://prove2.me/theorems/6957711a-0065-57fe-b1ff-801e8ddada9f
-- title:
--   Convergence Result
-- statement:
--   Definitions and structural lemmas for Convergence Result, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConvergenceResult.lean

import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_b8.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteNormEqDrViaPower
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
namespace GlobalTheory.HalfGeo
attribute [local instance] Over.cartesianMonoidalCategory
end GlobalTheory.HalfGeo


