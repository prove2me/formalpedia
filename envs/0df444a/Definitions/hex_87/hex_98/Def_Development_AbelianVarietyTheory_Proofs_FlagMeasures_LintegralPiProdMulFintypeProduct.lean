-- Prove2me | Definitions.hex_87.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralPiProdMulFintypeProduct
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralPiProdMulFintypeProduct
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T00:49:49.816906+00:00
-- url     : https://prove2.me/theorems/879874f3-e077-56a1-81b0-95ab9bfe0504
-- title:
--   Lintegral Pi Prod Mul Fintype Product
-- statement:
--   Definitions and structural lemmas for Lintegral Pi Prod Mul Fintype Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralPiProdMulFintypeProduct.lean

import Mathlib
import Definitions.hex_d5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFinEmb
import Definitions.hex_a9.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralFintypeProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
namespace GlobalTheory.StabUnfold
end GlobalTheory.StabUnfold


