-- Prove2me | Definitions.hex_41.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormGradientLeviIdentity
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormGradientLeviIdentity
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T09:09:38.297032+00:00
-- url     : https://prove2.me/theorems/41752c21-64da-51c1-bed5-f598b0b6c3eb
-- title:
--   Log Norm Gradient Levi Identity
-- statement:
--   Definitions and structural lemmas for Log Norm Gradient Levi Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogNormGradientLeviIdentity.lean

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_d1.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormLogPotentialFormula
import Definitions.hex_30.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtLogNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace GlobalTheory.LeviGradCoord
end GlobalTheory.LeviGradCoord


