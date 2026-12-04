-- Prove2me | Definitions.hex_aa.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstOfInvariantMod
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstOfInvariantMod
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T20:45:31.826954+00:00
-- url     : https://prove2.me/theorems/aa024b31-8717-5300-bbda-a44e148e7bee
-- title:
--   Const Of Invariant Mod
-- statement:
--   Definitions and structural lemmas for Const Of Invariant Mod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConstOfInvariantMod.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_05.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComparisonIsFiltered
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open scoped Formalism.Per
namespace GlobalTheory.FilInv
open GlobalTheory.DRFil
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P}
end GlobalTheory.FilInv


