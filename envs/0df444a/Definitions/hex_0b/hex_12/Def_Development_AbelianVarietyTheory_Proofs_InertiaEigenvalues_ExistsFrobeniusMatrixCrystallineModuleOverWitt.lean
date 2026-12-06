-- Prove2me | Definitions.hex_0b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusMatrixCrystallineModuleOverWitt
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusMatrixCrystallineModuleOverWitt
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T22:37:50.72937+00:00
-- url     : https://prove2.me/theorems/0b124a1e-4d25-5b45-96d8-6abb0347f33b
-- title:
--   Exists Frobenius Matrix Crystalline Module Over Witt
-- statement:
--   Definitions and structural lemmas for Exists Frobenius Matrix Crystalline Module Over Witt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFrobeniusMatrixCrystallineModuleOverWitt.lean

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_02.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowMulUnramifiedEqWittBcrisStatement
import Definitions.hex_f1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusIsDomainBdRIsField
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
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
noncomputable section
namespace GlobalTheory.SeedF
variable {l : ℕ} [Fact l.Prime]
end GlobalTheory.SeedF


