-- Prove2me | Definitions.hex_43.hex_51.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_MemKerPowIff
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_MemKerPowIff
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T09:52:24.639122+00:00
-- url     : https://prove2.me/theorems/4351e0ad-6420-53e5-8fb1-fbde7b8b3033
-- title:
--   Mem Ker Pow Iff
-- statement:
--   Definitions and structural lemmas for Mem Ker Pow Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/MemKerPowIff.lean

import Definitions.hex_9a.hex_55.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_CFDefs
import Definitions.hex_85.hex_d8.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_RationalRingEquivalences_IsLogCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.BasicNotions.CmpTie.LogF
open Reformulated.AutPerF
variable (l : ℕ) [Fact l.Prime]
abbrev B : Type := BdRPlus l (Cmp6.OC l)
abbrev u (ε : PreTilt ↥(PadicComplexInt l) l) : B l :=
  algebraMap (Ainf l (Cmp6.OC l)) (B l) (WittVector.teichmuller l ε)
abbrev sA (ε : PreTilt ↥(PadicComplexInt l) l) (n : ℕ) : B l :=
  ∑ i ∈ Finset.Ico 1 n, algebraMap ℚ (B l) ((-1) ^ (i + 1) / i) * (u l ε - 1) ^ i
end Formalism.BasicNotions.CmpTie.LogF


