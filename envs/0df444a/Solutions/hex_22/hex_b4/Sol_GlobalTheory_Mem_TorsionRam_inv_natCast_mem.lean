-- Prove2me | solution 1 for GlobalTheory.Mem.TorsionRam.inv_natCast_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:20:00.578219+00:00
-- url     : https://prove2.me/submissions/969deec7-09a7-4d97-b36c-c51d204988dc

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_1e.hex_aa.Def_Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
import Definitions.hex_09.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsLineOfAddAddEqZero
import Definitions.hex_ba.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NatCastMulFinrankMemDifferentIdeal
import Definitions.hex_7e.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvdDiscrTorsionField
import Theorems.hex_b0.hex_50.Thm_GlobalTheory_Mem_TorsionRam_valuation_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Fld
open scoped nonZeroDivisors IntermediateField
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.TorsionRam
open WeierstrassCurve WeierstrassCurve.Affine
variable {F H M : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Field M] [NumberField M]
namespace GlobalTheory.Mem.TorsionRam
theorem _root_.solution (w : HeightOneSpectrum (𝓞 M)) {n : ℕ} (hn : (n : 𝓞 M) ∉ w.asIdeal) :
    (n : M)⁻¹ ∈ (w.valuation M).valuationSubring := by
  have := valuation_eq_one w hn
  rw [RingOfIntegers.coe_eq_algebraMap, map_natCast] at this
  rw [Valuation.mem_valuationSubring_iff, map_inv₀, this, inv_one]
end GlobalTheory.Mem.TorsionRam
