-- Prove2me | Definitions.hex_65.hex_19.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexPerDvd
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexPerDvd
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T10:53:01.575389+00:00
-- url     : https://prove2.me/theorems/651976eb-b1e8-5a37-acee-065995605735
-- title:
--   Rel Index Per Dvd
-- statement:
--   Definitions and structural lemmas for Rel Index Per Dvd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RelIndexPerDvd.lean

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
namespace GlobalTheory.MomT.IdxBound
variable {E : Type} [Field E] [NumberField E] [StarRing E] {a b : ℕ}
end GlobalTheory.MomT.IdxBound


