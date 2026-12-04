-- Prove2me | solution 1 for GroundTheory.ProfCoh.CyclotomicLayer.exists_toZModPow_degreeComponent_pow_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:58:08.894432+00:00
-- url     : https://prove2.me/submissions/ea48941b-5aeb-4c03-b0b3-4dd98fff689a

import Mathlib
import Definitions.hex_1e.hex_57.Def_GroundTheory_GlobalFields_CyclotomicCharacters_DegreeDecomposition
import Definitions.hex_56.hex_35.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalDegrees_Layers
import Definitions.hex_78.hex_85.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalDegrees_Decomposition
import Theorems.hex_00.hex_31.Thm_GroundTheory_ProfCoh_CyclotomicLayer_exists_toZModPow_degreeComponent_ne_zero
import Theorems.hex_d3.hex_58.Thm_GroundTheory_ProfCoh_CyclotomicLayer_exists_unit_modCharacter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IntermediateField GroundTheory.Global GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract
open scoped GroundTheory.LocalField.Abstract Pointwise
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.ProfCoh.CyclotomicLayer
namespace GroundTheory.ProfCoh.CyclotomicLayer
theorem _root_.solution (q : Nat.Primes) (p : ℕ) [Fact p.Prime]
    {c : ℕ} (hc : c ≠ 0) :
    ∃ n, ∀ (P : Ideal (𝓞 ℚ̄)) [P.IsPrime] [P.LiesOver (Ideal.span {(p : ℤ)})],
      ∃ σ ∈ MulAction.stabilizer Gal(ℚ̄/ℚ) P,
        PadicInt.toZModPow n (Multiplicative.toAdd (degreeComponent q (σ ^ c))) ≠ 0 := by
  obtain ⟨u, hu, hP⟩ := exists_unit_modCharacter q p
  have hw : padicUnitsLog q (u ^ c) ≠ 1 := by
    rw [map_pow]
    intro h
    apply hu
    have h' : c • Multiplicative.toAdd (padicUnitsLog q u) = 0 := by
      rw [← toAdd_pow, h, toAdd_one]
    rw [← ofAdd_toAdd (padicUnitsLog q u), (smul_eq_zero.1 h').resolve_left hc, ofAdd_zero]
  obtain ⟨n, hn⟩ := exists_toZModPow_degreeComponent_ne_zero q (u ^ c) hw
  refine ⟨n, fun P _ _ => ?_⟩
  obtain ⟨σ, hσ, hσu⟩ := hP P (n + unitsLevel q) (by have := unitsLevel_ne_zero (q : ℕ); omega)
  refine ⟨σ, hσ, hn _ ?_⟩
  rw [map_pow, hσu, ← map_pow, coe_redUnits]
end GroundTheory.ProfCoh.CyclotomicLayer
