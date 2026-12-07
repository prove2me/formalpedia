-- Prove2me | Definitions.hex_9c.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisDecompTameCoverAction
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisDecompTameCoverAction
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T11:27:16.093316+00:00
-- url     : https://prove2.me/theorems/9c7cb0f3-9d0e-512c-8f77-bad95196b383
-- title:
--   Exists Galois Decomp Tame Cover Action
-- statement:
--   Definitions and structural lemmas for Exists Galois Decomp Tame Cover Action, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGaloisDecompTameCoverAction.lean

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_b8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisQlEqGaloisKPrimeMulGaloisKinftyStatement
import Definitions.hex_dc.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisActionCyclotomicPowerStatement
import Definitions.hex_71.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KummerMemFqOfMemGKinfStatement
import Definitions.hex_e9.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCoversTameOfFrobeniusTeichmullerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
namespace GlobalTheory.TameCoverGen
end GlobalTheory.TameCoverGen


