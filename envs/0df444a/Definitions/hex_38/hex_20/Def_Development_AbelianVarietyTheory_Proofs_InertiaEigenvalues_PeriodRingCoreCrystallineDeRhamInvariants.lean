-- Prove2me | Definitions.hex_38.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodRingCoreCrystallineDeRhamInvariants
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodRingCoreCrystallineDeRhamInvariants
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T07:06:18.093493+00:00
-- url     : https://prove2.me/theorems/38206081-385b-5df2-b950-8df5e49aedce
-- title:
--   Period Ring Core Crystalline De Rham Invariants
-- statement:
--   Definitions and structural lemmas for Period Ring Core Crystalline De Rham Invariants, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PeriodRingCoreCrystallineDeRhamInvariants.lean

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc
open scoped Formalism.Per NNReal
namespace GlobalTheory.MemLoc
variable {l : ℕ} [Fact l.Prime]
end GlobalTheory.MemLoc


