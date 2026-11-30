-- Prove2me | Definitions.hex_2b.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WittIdxOfParallelSig
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_WittIdxOfParallelSig
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T12:45:28.692486+00:00
-- url     : https://prove2.me/theorems/2be5c030-e611-5fd5-93ca-33702607c465
-- title:
--   Witt Idx Of Parallel Sig
-- statement:
--   Definitions and structural lemmas for Witt Idx Of Parallel Sig, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/WittIdxOfParallelSig.lean

import Mathlib
import Definitions.hex_90.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_WittIndexParallel
import Definitions.hex_20.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeOfIsotropicSignature
import Definitions.hex_72.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_LandherrAndLandherrSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.BasicNotions Formalism.BasicNotions.TH
namespace GlobalTheory.ParallelWitt
section CM
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
attribute [local instance] IsCMField.starRing
end CM
open GlobalTheory.IndefiniteRowSideFullHecke.WittIndexParallel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.ParallelWitt
end


