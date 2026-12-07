-- Prove2me | Definitions.hex_87.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdDvdNorm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdDvdNorm
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T12:45:24.488937+00:00
-- url     : https://prove2.me/theorems/87d33f1f-3205-5394-9890-3a9efbc93f55
-- title:
--   Prod Dvd Norm
-- statement:
--   Definitions and structural lemmas for Prod Dvd Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdDvdNorm.lean

import Mathlib
import Definitions.hex_e8.hex_de.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_LtChar
import Definitions.hex_1e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjCongr
import Definitions.hex_ea.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUnramifiedPeriodAinfUnit
import Definitions.hex_2b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyClosureHomTiltField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.AinfK GlobalTheory.AcrisK GlobalTheory.BKReal Formalism.BasicNotions.Examples₂.LB
open scoped Formalism.Per
namespace GlobalTheory.ConjNorm
section Norm
variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]
end Norm
variable {l : ℕ} [hl : Fact l.Prime] (K : FinExt l)
end GlobalTheory.ConjNorm
end


