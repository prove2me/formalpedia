-- Prove2me | solution 1 for GlobalTheory.measure_le_of_isFundamentalDomain_of_ae_covers
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T06:31:57.764175+00:00
-- url     : https://prove2.me/submissions/d88fb4bd-13d9-4b34-9eaf-125fb14f0db4

import Mathlib
import Definitions.hex_61.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EncardSmulMemLeEncardSmulInterNonempty
import Theorems.hex_d0.hex_48.Thm_GlobalTheory_encard_smul_mem_le_encard_smul_inter_nonempty
import Theorems.hex_4c.hex_fe.Thm_GlobalTheory_tsum_indicator_smul_eq_encard
import Theorems.hex_11.hex_3f.Thm_GlobalTheory_sum_restrict_preimage_smul_le
import Theorems.hex_b5.hex_00.Thm_GlobalTheory_setLIntegral_le_mul_of_ae_covers
import Theorems.hex_29.hex_6f.Thm_GlobalTheory_setIntegral_le_mul_of_ae_covers
import Theorems.hex_74.hex_f0.Thm_GlobalTheory_setLIntegral_le_mul_of_isFundamentalDomain
import Theorems.hex_5b.hex_38.Thm_GlobalTheory_setLIntegral_le_encard_mul_of_ae_covers
import Theorems.hex_4e.hex_ce.Thm_GlobalTheory_ae_encard_smul_mem_le_one
import Theorems.hex_ef.hex_eb.Thm_GlobalTheory_setLIntegral_le_of_isFundamentalDomain_of_ae_covers

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Pointwise
open GlobalTheory
variable {G X : Type*} [Group G] [MulAction G X]
variable [MeasurableSpace X] {μ : Measure X} [MeasurableConstSMul G X]
  [SMulInvariantMeasure G X μ] [Countable G] {B D : Set X}
namespace GlobalTheory
theorem _root_.solution {D' : Set X}
    (hD : IsFundamentalDomain G D μ) (hD' : ∀ᵐ x ∂μ, ∃ g : G, g • x ∈ D') : μ D ≤ μ D' := by
  simpa using setLIntegral_le_of_isFundamentalDomain_of_ae_covers hD hD' (u := fun _ => 1)
    (fun _ _ => rfl)
end GlobalTheory
