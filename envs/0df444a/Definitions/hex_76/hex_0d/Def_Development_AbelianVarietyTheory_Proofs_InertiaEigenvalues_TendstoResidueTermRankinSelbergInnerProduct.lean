-- Prove2me | Definitions.hex_76.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TendstoResidueTermRankinSelbergInnerProduct
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TendstoResidueTermRankinSelbergInnerProduct
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:11:20.476424+00:00
-- url     : https://prove2.me/theorems/760d5810-7d11-561c-ba45-42a9d82ec951
-- title:
--   Tendsto Residue Term Rankin Selberg Inner Product
-- statement:
--   Definitions and structural lemmas for Tendsto Residue Term Rankin Selberg Inner Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TendstoResidueTermRankinSelbergInnerProduct.lean

import Mathlib
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfMemSmoothSpan
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DifferentiableIntegralMulCpow
import Definitions.hex_49.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegrableOnAbsDetRpowLeOneFundamentalDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CuspRep GlobalTheory.UnitaryBC GroundTheory.Global.IdeleGroup Formalism.L2.Host
open GlobalTheory.CuspRep.CuspidalL2GL
open scoped nonZeroDivisors ENNReal
namespace GlobalTheory.RSThetaRes
def lowSum (T s t : ℝ) : ℝ := ∑' n : ℤ, if T ^ n * t ≤ 1 then (T ^ n * t) ^ s else 0
end GlobalTheory.RSThetaRes
namespace GlobalTheory.RSThetaRes
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
end GlobalTheory.RSThetaRes
namespace GlobalTheory.RSThetaRes
end GlobalTheory.RSThetaRes


