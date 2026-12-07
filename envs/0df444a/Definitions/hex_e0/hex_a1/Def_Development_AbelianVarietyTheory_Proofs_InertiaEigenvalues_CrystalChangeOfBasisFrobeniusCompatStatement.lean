-- Prove2me | Definitions.hex_e0.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystalChangeOfBasisFrobeniusCompatStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystalChangeOfBasisFrobeniusCompatStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T11:21:50.901385+00:00
-- url     : https://prove2.me/theorems/e0a10b28-91e6-5b2b-a7e2-88ef3691a123
-- title:
--   Crystal Change Of Basis Frobenius Compat Statement
-- statement:
--   Definitions and structural lemmas for Crystal Change Of Basis Frobenius Compat Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrystalChangeOfBasisFrobeniusCompatStatement.lean

import Mathlib
import Definitions.hex_26.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystalChangeOfBasisFrobeniusCompat
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_aa.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBreuilKisinModuleBasisOfFCrystal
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


