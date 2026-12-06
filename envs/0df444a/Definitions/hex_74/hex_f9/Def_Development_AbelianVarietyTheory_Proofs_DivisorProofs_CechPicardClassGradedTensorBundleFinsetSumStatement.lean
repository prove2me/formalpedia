-- Prove2me | Definitions.hex_74.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechPicardClassGradedTensorBundleFinsetSumStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechPicardClassGradedTensorBundleFinsetSumStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T18:57:49.379077+00:00
-- url     : https://prove2.me/theorems/74f9f0d9-78e3-59e1-8d5d-8ae88ad0c0f0
-- title:
--   Cech Picard Class Graded Tensor Bundle Finset Sum Statement
-- statement:
--   Definitions and structural lemmas for Cech Picard Class Graded Tensor Bundle Finset Sum Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechPicardClassGradedTensorBundleFinsetSumStatement.lean

import Mathlib
import Definitions.hex_10.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechPicardClassGradedTensorBundleFinsetSum
import Mathlib
import Definitions.hex_81.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAmpleLBOfFiniteFibres
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.FlagMod GlobalTheory.FlagPlucker


