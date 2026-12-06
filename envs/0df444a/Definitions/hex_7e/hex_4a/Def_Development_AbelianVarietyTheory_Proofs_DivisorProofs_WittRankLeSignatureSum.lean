-- Prove2me | Definitions.hex_7e.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittRankLeSignatureSum
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittRankLeSignatureSum
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T22:34:12.65282+00:00
-- url     : https://prove2.me/theorems/7e4a077c-b203-5947-a822-dcd85cab379c
-- title:
--   Witt Rank Le Signature Sum
-- statement:
--   Definitions and structural lemmas for Witt Rank Le Signature Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittRankLeSignatureSum.lean

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
noncomputable section
namespace GlobalTheory.WittBoundSkew
open Matrix
open scoped ComplexOrder
end GlobalTheory.WittBoundSkew


