-- Prove2me | Definitions.hex_d3.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterOfSpectralResult
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterOfSpectralResult
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:43:31.895331+00:00
-- url     : https://prove2.me/theorems/d32c53f3-ffd6-519b-9d03-49f37b84fa20
-- title:
--   Character Of Spectral Result
-- statement:
--   Definitions and structural lemmas for Character Of Spectral Result, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterOfSpectralResult.lean

import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_eb.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralPointExtensionSplit
import Definitions.hex_c3.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionSectionPullback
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
namespace GlobalTheory.HalfGeo
open GlobalTheory.HTMap GlobalTheory.HtChar
end GlobalTheory.HalfGeo


