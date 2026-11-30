-- Prove2me | Definitions.hex_91.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryComplementOpenDense
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryComplementOpenDense
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T09:49:25.843811+00:00
-- url     : https://prove2.me/theorems/91f8a24e-1081-4d29-9381-b263355429c9
-- title:
--   Boundary Complement Open Dense
-- statement:
--   Definitions and structural lemmas for Boundary Complement Open Dense, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryComplementOpenDense.lean

import Mathlib
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open ReciprocityTheory.AnForm.M
noncomputable section
namespace GlobalTheory.SectionZero
variable {D : ℕ} {Y : Type} [TopologicalSpace Y]
end GlobalTheory.SectionZero


