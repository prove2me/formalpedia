-- Prove2me | solution 1 for GlobalTheory.ExpChoice.point_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:51:27.195183+00:00
-- url     : https://prove2.me/submissions/2095cc24-bd5d-4245-bdad-abc35867126c

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_2b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BijectiveAlgebraMapIntegralClosureOfBirational
import Definitions.hex_15.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowerSectionSpecialFibre
import Theorems.hex_b1.hex_a9.Thm_GlobalTheory_ExpChoice_exists_unit_mul_zpow
import Theorems.hex_eb.hex_4d.Thm_GlobalTheory_ExpChoice_regAt_unit_mul_zpow_iff
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1b.hex_f6.Thm_GlobalTheory_Cartier_unitAt_fnOf_iff
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits GlobalTheory.Cartier
open GlobalTheory GlobalTheory.ExpChoice
variable {X : Scheme.{0}} [IsIntegral X]
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.ExpChoice
theorem _root_.solution {z : X} [IsDiscreteValuationRing (X.presheaf.stalk z)] (π : Γ(X, ⊤))
    (hπ0 : fnOf ⊤ trivial π ≠ 0) (hz : z ∉ X.basicOpen π) (L : LB X) (τ : L.ι → X.functionFieldˣ) (hL : L.IsLB)
    (hr : IsRatSec L τ) :
    ∃ (p : X.functionField) (m t : ℤ), p ≠ 0 ∧ 1 ≤ m ∧
      (∀ u, UnitAt z u → ∀ k : ℤ, RegAt z (u * p ^ k) ↔ 0 ≤ k) ∧
      (∃ u, UnitAt z u ∧ fnOf ⊤ trivial π = u * p ^ m) ∧
      ∀ i, z ∈ L.U i → ∃ v, UnitAt z v ∧ (τ i : X.functionField) = v * p ^ t := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (X.presheaf.stalk z)
  have hp : algebraMap _ X.functionField ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (X.presheaf.stalk z) X.functionField)).2 hϖ.ne_zero
  have hzt : z ∈ (⊤ : X.Opens) := trivial
  obtain ⟨m, u, hu, hm⟩ := exists_unit_mul_zpow hϖ hπ0
  obtain ⟨j, hj⟩ := exists_chart hL z
  obtain ⟨t, w, hw, ht⟩ := exists_unit_mul_zpow hϖ (τ j).ne_zero
  refine ⟨_, m, t, hp, ?_, fun u hu k => regAt_unit_mul_zpow_iff hϖ hu k, ⟨u, hu, hm⟩, ?_⟩
  · have h0 : 0 ≤ m := (regAt_unit_mul_zpow_iff hϖ hu m).1 (hm ▸ regAt_fnOf hzt trivial π)
    have h1 : m ≠ 0 := by
      rintro rfl
      rw [zpow_zero, mul_one] at hm
      exact hz ((unitAt_fnOf_iff hzt trivial π).1 (hm ▸ hu))
    omega
  · intro i hi
    have hij : z ∈ L.U i ⊓ L.U j := ⟨hi, hj⟩
    refine ⟨fnOf _ (gen_mem hij) (L.g i j : Γ(X, L.U i ⊓ L.U j)) * w,
      (unitAt_fnOf hij _ _).mul hw, ?_⟩
    rw [hr i j (gen_mem hij), ht, mul_assoc]
end GlobalTheory.ExpChoice
