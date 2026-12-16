-- Prove2me | Definitions.hex_5c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SInfMulNormPlk
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SInfMulNormPlk
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T18:26:46.584295+00:00
-- url     : https://prove2.me/theorems/5c867dca-c950-5e61-9307-4cf5ba382c96
-- title:
--   SInf Mul Norm Plk
-- statement:
--   Definitions and structural lemmas for SInf Mul Norm Plk, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SInfMulNormPlk.lean

import Mathlib
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_94.hex_18.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsIntegralPivotDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjSpace GlobalTheory.FlagEmb
open Formalism.MainNotions.DIV.Cons (intO)
namespace GlobalTheory.FlagEmb.GradedNorm
open Matrix
end GlobalTheory.FlagEmb.GradedNorm


