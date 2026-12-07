-- Prove2me | Definitions.hex_64.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusStratificationCoeffEqConnectionPow
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusStratificationCoeffEqConnectionPow
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T11:14:53.45441+00:00
-- url     : https://prove2.me/theorems/64c15b46-a075-5a02-97be-6a6bae82e874
-- title:
--   Frobenius Stratification Coeff Eq Connection Pow
-- statement:
--   Definitions and structural lemmas for Frobenius Stratification Coeff Eq Connection Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusStratificationCoeffEqConnectionPow.lean

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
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
namespace GlobalTheory.TaylorStrat
def idl (K : Type) [Field K] : Ideal K⟦X⟧⟦X⟧ := Ideal.span {C (X : K⟦X⟧), X}
end GlobalTheory.TaylorStrat
namespace GlobalTheory.TaylorStrat
end GlobalTheory.TaylorStrat


