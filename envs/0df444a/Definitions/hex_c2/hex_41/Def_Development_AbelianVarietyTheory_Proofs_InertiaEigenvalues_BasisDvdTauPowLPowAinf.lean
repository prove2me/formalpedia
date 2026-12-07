-- Prove2me | Definitions.hex_c2.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BasisDvdTauPowLPowAinf
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BasisDvdTauPowLPowAinf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T11:07:13.284104+00:00
-- url     : https://prove2.me/theorems/c2412a2f-cd2f-5a2c-8314-80ba48a53dff
-- title:
--   Basis Dvd Tau Pow LPow Ainf
-- statement:
--   Definitions and structural lemmas for Basis Dvd Tau Pow LPow Ainf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BasisDvdTauPowLPowAinf.lean

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_a0.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBoundedPeriodsDiscAinfStatement
import Definitions.hex_90.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NullPowerSeriesOfNullAinfMulStatement
import Definitions.hex_6d.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinExistsAdicSumOfNullFamilyStatement
import Definitions.hex_a4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfJAdicLimitEqDiscSumStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open Matrix
noncomputable section
namespace GlobalTheory.BSP.HeightSprime
end GlobalTheory.BSP.HeightSprime


