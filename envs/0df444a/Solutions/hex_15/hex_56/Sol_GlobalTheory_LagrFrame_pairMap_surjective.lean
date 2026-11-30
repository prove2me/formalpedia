-- Prove2me | solution 1 for GlobalTheory.LagrFrame.pairMap_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:17:51.336259+00:00
-- url     : https://prove2.me/submissions/30d6b000-4807-4a70-9adb-4c9f0bd0d262

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatMatrixTranslationModulationIrreduc
import Definitions.hex_68.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianCombinedIsotropic
import Theorems.hex_a8.hex_43.Thm_GlobalTheory_LagrFrame_eq_zero_of_form
import Theorems.hex_ca.hex_83.Thm_GlobalTheory_LagrFrame_pairMap_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
open scoped Matrix Topology
open GlobalTheory
open GlobalTheory.LagrFrame
variable {k : Type} [Field k] {κ : Type} [Fintype κ]
namespace GlobalTheory.LagrFrame
theorem _root_.solution {m : ℕ} (g : Fin m → (κ → k) × (κ → k)) (hg : LinearIndependent k g) :
    Function.Surjective (pairMap g) := by
  rw [← LinearMap.dualMap_injective_iff, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro ψ hψ
  have key : ∑ j, ψ (fun j' => if j = j' then 1 else 0) • g j = 0 := by
    apply eq_zero_of_form
    intro v
    have h1 := LinearMap.congr_fun hψ v
    rw [LinearMap.dualMap_apply, LinearMap.zero_apply, LinearMap.pi_apply_eq_sum_univ] at h1
    rw [map_sum]
    refine (Finset.sum_congr rfl fun j _ => ?_).trans h1
    rw [map_smul, smul_eq_mul, smul_eq_mul, pairMap_apply, mul_comm]
  have hz := (Fintype.linearIndependent_iff.1 hg) _ key
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.pi_apply_eq_sum_univ ψ x]
  simp [hz]
end GlobalTheory.LagrFrame
