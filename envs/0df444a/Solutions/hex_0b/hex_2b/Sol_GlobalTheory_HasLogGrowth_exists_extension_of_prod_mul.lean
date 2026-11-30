-- Prove2me | solution 1 for GlobalTheory.HasLogGrowth.exists_extension_of_prod_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:14:33.869777+00:00
-- url     : https://prove2.me/submissions/7568c6b6-383f-4e0c-b59c-414c259d8466

import Mathlib
import Definitions.hex_47.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_SmulOneLeAndLeSmulOneIffEigenvalues
import Definitions.hex_b2.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NeZeroOnHyperplaneOfEventuallyNeZero
import Definitions.hex_d4.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ContinuousNormMulOneAddAbsLogPow
import Theorems.hex_a1.hex_2b.Thm_GlobalTheory_HasLogGrowth_eq_zero_of_eq_coord_mul
import Theorems.hex_78.hex_94.Thm_GlobalTheory_exists_eq_coord_mul_of_isOpen
import Theorems.hex_25.hex_83.Thm_GlobalTheory_HasLogGrowthEntries_of_continuousOn
import Theorems.hex_3c.hex_fd.Thm_GlobalTheory_IsLogBounded_of_continuousOn
import Theorems.hex_85.hex_39.Thm_GlobalTheory_notMem_coordDivisor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set
open scoped ComplexOrder MatrixOrder
open GlobalTheory
open Filter Metric Function Asymptotics
open scoped Topology
variable {ι : Type*} [Fintype ι] {S : Finset ι} {U : Set (ι → ℂ)}
namespace GlobalTheory
namespace HasLogGrowth
theorem _root_.solution (hU : IsOpen U) {f : (ι → ℂ) → ℂ}
    (hf : HasLogGrowth S id U f) (l : List ι) (hl : ∀ j ∈ l, j ∈ S) :
    ∀ h : (ι → ℂ) → ℂ, DifferentiableOn ℂ h U →
      (∀ z ∈ U, z ∉ coordDivisor S id → h z = (l.map z).prod * f z) →
      ∃ f' : (ι → ℂ) → ℂ, DifferentiableOn ℂ f' U ∧ Set.EqOn f' f (U \ coordDivisor S id) := by
  induction l with
  | nil =>
    intro h hh he
    refine ⟨h, hh, fun z hz => ?_⟩
    simpa using he z hz.1 hz.2
  | cons j l ih =>
    intro h hh he
    have hjS : j ∈ S := hl j (by simp)
    have hlS : ∀ i ∈ l, i ∈ S := fun i hi => hl i (by simp [hi])
    have hq : HasLogGrowth S id U fun z => (l.map z).prod * f z :=
      (HasLogGrowth.of_continuousOn
        (continuous_list_prod l fun i _ => continuous_apply i).continuousOn).mul hf
    have hvan : ∀ z ∈ U, z j = 0 → h z = 0 := fun z hz hzj =>
      hq.eq_zero_of_eq_coord_mul hU hh.continuousOn
        (fun y hy hyB => by
          rw [he y hy hyB, List.map_cons, List.prod_cons, mul_assoc]) hz hzj
    obtain ⟨g, hg, hhg⟩ := exists_eq_coord_mul_of_isOpen hU hh j hvan
    refine ih hlS g hg fun z hz hzB => ?_
    have hzj : z j ≠ 0 := (notMem_coordDivisor.mp hzB) j hjS
    have := he z hz hzB
    rw [hhg z hz, List.map_cons, List.prod_cons, mul_assoc] at this
    exact mul_left_cancel₀ hzj this
end HasLogGrowth
end GlobalTheory
