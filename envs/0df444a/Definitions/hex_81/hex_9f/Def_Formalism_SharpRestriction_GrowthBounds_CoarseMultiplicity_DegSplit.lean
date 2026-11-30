-- Prove2me | Definitions.hex_81.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_DegSplit
-- name    : Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_DegSplit
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T12:40:47.618739+00:00
-- url     : https://prove2.me/theorems/819fefef-3630-5317-8fcf-ad586dd0cc5e
-- title:
--   Deg Split
-- statement:
--   Definitions and structural lemmas for Deg Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/DegSplit.lean

import Definitions.hex_33.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_FTDefs
import Definitions.hex_83.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentChainDegreeEven
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable {s r : ℕ}
def OmB (p : ℕ) (S : SegData s) (aTop : Fin s → ℕ) (aPlus : ℕ) (b : SegBlock s r) (ω : BVar (2 * s + 1) r S.t → ℕ)
    (ωL : Fin (2 * s + 1 + 1) → ℕ) : ℕ :=
  (∑ l : Fin S.t, (coarseA p S b (uTop S l) - b.o (uTop S l)) * ω (Sum.inr (Fin.castSucc l, false))) +
    (aPlus - b.oPlus) * ω (Sum.inr (Fin.last S.t, false)) +
    (∑ a : Fin (2 * s + 1), (segChain p S aTop b).deg a * ωL (Fin.castSucc a)) + S.bPlus * ωL (Fin.last _)
end Formalism.MainNotions.ColumnSystems.Pf


