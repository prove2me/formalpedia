-- Prove2me | Definitions.hex_1d.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneMemOfFrobeniusLinkedBoundedSeriesIdeals
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneMemOfFrobeniusLinkedBoundedSeriesIdeals
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T11:22:03.841008+00:00
-- url     : https://prove2.me/theorems/1d836c78-e5b9-5400-a6b9-17d02a574118
-- title:
--   One Mem Of Frobenius Linked Bounded Series Ideals
-- statement:
--   Definitions and structural lemmas for One Mem Of Frobenius Linked Bounded Series Ideals, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/OneMemOfFrobeniusLinkedBoundedSeriesIdeals.lean

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_f6.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BddOfMemLdivSet
import Definitions.hex_a8.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimitiveGeneratorBoundedMultipleSetStatement
import Definitions.hex_19.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormConstantCoeffEqOneOfEisensteinFrobeniusCycleStatement
import Definitions.hex_b2.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralInversePowerSeriesOfUnitConstantCoStatement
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
noncomputable section
namespace GlobalTheory.BK.GcdCore
variable {K : Type} [NormedField K] [IsUltrametricDist K]
end GlobalTheory.BK.GcdCore


