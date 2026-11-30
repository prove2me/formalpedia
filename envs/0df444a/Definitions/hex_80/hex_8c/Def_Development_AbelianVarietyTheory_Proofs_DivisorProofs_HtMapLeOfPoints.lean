-- Prove2me | Definitions.hex_80.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HtMapLeOfPoints
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HtMapLeOfPoints
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T12:52:17.72857+00:00
-- url     : https://prove2.me/theorems/808cc177-dd76-4085-9699-05ddcb57c695
-- title:
--   Ht Map Le Of Points
-- statement:
--   Definitions and structural lemmas for Ht Map Le Of Points, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HtMapLeOfPoints.lean

import Mathlib
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_cd.hex_b0.Def_Formalism_MeanHeightDescent_DivisionInequalityWithCovolume
import Definitions.hex_e8.hex_c3.Def_Formalism_MeanHeightDescent_CovolumeFullAssemblyWeighted
import Definitions.hex_e5.hex_cf.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_PDescentCutA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField GlobalTheory.AllWt
noncomputable section
namespace GlobalTheory.DescentFamily
open Formalism.HN
section
variable {K : Type} [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K]
  {V ι : Type} [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]
  {W κ : Type} [AddCommGroup W] [Module K W] [Fintype κ] [DecidableEq κ]
end
end GlobalTheory.DescentFamily


