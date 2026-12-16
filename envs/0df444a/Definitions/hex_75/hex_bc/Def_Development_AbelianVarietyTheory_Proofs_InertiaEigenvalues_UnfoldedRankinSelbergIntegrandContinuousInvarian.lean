-- Prove2me | Definitions.hex_75.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnfoldedRankinSelbergIntegrandContinuousInvarian
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnfoldedRankinSelbergIntegrandContinuousInvarian
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:14:50.497768+00:00
-- url     : https://prove2.me/theorems/75bc4a75-6750-540a-8a80-c705b4dcc995
-- title:
--   Unfolded Rankin Selberg Integrand Continuous Invarian
-- statement:
--   Definitions and structural lemmas for Unfolded Rankin Selberg Integrand Continuous Invarian, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnfoldedRankinSelbergIntegrandContinuousInvarian.lean

import Mathlib
import Definitions.hex_ec.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocFacOfNeg
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnrOutside
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.JSW GroundTheory.Global.IdeleGroup Formalism.L2.Host Formalism.UG GlobalTheory.LFun
open scoped ENNReal nonZeroDivisors Classical
noncomputable section
namespace GlobalTheory.RSCellB
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
end GlobalTheory.RSCellB
namespace GlobalTheory.RSCellB
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
end GlobalTheory.RSCellB
end


