-- Prove2me | Definitions.hex_75.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugatePeriodMemFiltrationZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugatePeriodMemFiltrationZero
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T12:46:15.20472+00:00
-- url     : https://prove2.me/theorems/75071f57-51ef-512f-83e0-f1062096b1ab
-- title:
--   Conjugate Period Mem Filtration Zero
-- statement:
--   Definitions and structural lemmas for Conjugate Period Mem Filtration Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugatePeriodMemFiltrationZero.lean

import Mathlib
import Definitions.hex_e8.hex_de.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_LtChar
import Definitions.hex_1e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjCongr
import Definitions.hex_15.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFilPIffEvPt
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_fb.hex_d5.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisIncl
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.PMC GlobalTheory.AinfK GlobalTheory.AcrisK GlobalTheory.BKReal GlobalTheory.ConjPeriod
open scoped Formalism.Per
noncomputable section
namespace GlobalTheory.ConjPeriod
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P}
abbrev plusR (l : ℕ) [Fact l.Prime] : Subring (Per.BdR l) := (algebraMap (Per.BdRp l) (Per.BdR l)).range
end GlobalTheory.ConjPeriod
end


