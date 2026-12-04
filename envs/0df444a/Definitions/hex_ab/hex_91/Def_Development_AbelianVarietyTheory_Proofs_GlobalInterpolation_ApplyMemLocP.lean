-- Prove2me | Definitions.hex_ab.hex_91.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ApplyMemLocP
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ApplyMemLocP
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T18:07:51.128856+00:00
-- url     : https://prove2.me/theorems/ab911767-7dd0-550c-8070-ad88d9c44b0e
-- title:
--   Apply Mem Loc P
-- statement:
--   Definitions and structural lemmas for Apply Mem Loc P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ApplyMemLocP.lean

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable
  GlobalTheory.MomT
noncomputable section
namespace GlobalTheory.AdjMem
variable {E : Type} [Field E] [NumberField E] [StarRing E] {a b : ℕ}
end GlobalTheory.AdjMem


