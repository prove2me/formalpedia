-- Prove2me | Definitions.hex_ea.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_PartitionSolutions_PartOp
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_PartitionSolutions_PartOp
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T00:45:35.717554+00:00
-- url     : https://prove2.me/theorems/ea038b25-5f97-5c2d-80c9-748073996137
-- title:
--   Part Op
-- statement:
--   Definitions and structural lemmas for Part Op, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConjugateRepresentations/PartitionSolutions/PartOp.lean

import Definitions.hex_99.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_PartitionSolutions_SplitFacts
import Definitions.hex_30.hex_e9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_PartitionSolutions_PartMem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory.V.Lit UpperTheory.V.Lit.Dr
namespace UpperTheory.V.Cj.A
section
variable {Γ V S I : Type} [Group Γ] [NormedAddCommGroup V] [NormedSpace ℝ V] [MulAction Γ I] {d : ℕ}
  {G : Dr.Geo Γ V S d} {φ : I → S → V → ℝ}
end
end UpperTheory.V.Cj.A


