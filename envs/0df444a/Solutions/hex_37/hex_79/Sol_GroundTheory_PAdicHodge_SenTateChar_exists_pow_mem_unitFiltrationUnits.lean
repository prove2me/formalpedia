-- Prove2me | solution 1 for GroundTheory.PAdicHodge.SenTateChar.exists_pow_mem_unitFiltrationUnits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:51:39.180395+00:00
-- url     : https://prove2.me/submissions/d883c10b-c0de-4740-83f5-78cddfa0fbab

import Mathlib
import Definitions.hex_0b.hex_99.Def_GroundTheory_LocalFields_PadicExp
import Definitions.hex_82.hex_f9.Def_GroundTheory_LocalFields_UnitsPowers
import Definitions.hex_71.hex_39.Def_GroundTheory_LocalFields_PrincipalUnitsModule
import Definitions.hex_b1.hex_e4.Def_GroundTheory_PAdicHodge_FieldOfNormsRam
import Definitions.hex_8c.hex_41.Def_GroundTheory_LocalFields_Examples
import Definitions.hex_03.hex_75.Def_GroundTheory_PAdicHodge_SenTateCharUnitPow
import Theorems.hex_80.hex_2a.Thm_GroundTheory_PAdicHodge_SenTateChar_not_dvd_card_residueField_sub_one
import Theorems.hex_0f.hex_29.Thm_GroundTheory_PAdicHodge_SenTateChar_pow_card_sub_one_mem_unitFiltration
import Theorems.hex_e3.hex_4d.Thm_GroundTheory_PAdicHodge_SenTateChar_pow_prime_pow_mem_unitFiltrationUnits
import Theorems.hex_bd.hex_6a.Thm_GroundTheory_LocalField_unitFiltrationUnits_antitone


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.SenTateChar
open GroundTheory.LocalField ValuativeRel IsLocalRing
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable (p : ℕ) [hp : Fact p.Prime] [CharP 𝓀[K] p]
namespace GroundTheory.PAdicHodge.SenTateChar
theorem _root_.solution (n : ℕ) :
    ∃ c j : ℕ, ¬ p ∣ c ∧ ∀ u ∈ unitFiltrationUnits K 0, u ^ (c * p ^ j) ∈ unitFiltrationUnits K n := by
  refine ⟨Nat.card 𝓀[K] - 1, n, not_dvd_card_residueField_sub_one p, fun u hu => ?_⟩
  obtain ⟨v, -, rfl⟩ := hu
  have h1 : unitsIncl K (v ^ (Nat.card 𝓀[K] - 1)) ∈ unitFiltrationUnits K 1 :=
    ⟨_, pow_card_sub_one_mem_unitFiltration v, rfl⟩
  have h2 := pow_prime_pow_mem_unitFiltrationUnits p h1 n
  rw [map_pow, ← pow_mul] at h2
  exact unitFiltrationUnits_antitone (by omega) h2
end GroundTheory.PAdicHodge.SenTateChar
