-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.valuation_aeval_ltPoly_of_one_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:50:25.054879+00:00
-- url     : https://prove2.me/submissions/f2baa782-e2a1-46a3-bd86-fc20095cea1f

import Mathlib
import Definitions.hex_f6.hex_70.Def_GroundTheory_LocalFields_LubinTatePoints
import Definitions.hex_50.hex_55.Def_GroundTheory_LocalFields_Eisenstein
import Definitions.hex_91.hex_14.Def_GroundTheory_LocalFields_LubinTateTorsion
import Theorems.hex_f1.hex_63.Thm_GroundTheory_LocalField_FormalGroup_aeval_ltPoly
import Theorems.hex_80.hex_02.Thm_GroundTheory_LocalField_FormalGroup_valuation_algebraMap_lt_one_of_irreducible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel Polynomial
open GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {L : Type*} [Field L] [ValuativeRel L] [Algebra K L] [ValuativeExtension K L]
variable {π : 𝒪[K]}
namespace GroundTheory.LocalField.FormalGroup
theorem _root_.solution (hπ : Irreducible π) {z : L} (hz : 1 ≤ valuation L z) :
    valuation L (aeval z ((ltPoly π).map (algebraMap 𝒪[K] K))) = valuation L z ^ Nat.card 𝓀[K] := by
  have hq := one_lt_card_residueField' K
  rw [aeval_ltPoly, Valuation.map_add_eq_of_lt_right, map_pow]
  rw [map_mul, map_pow]
  calc valuation L (algebraMap K L (π : K)) * valuation L z < valuation L z :=
        mul_lt_of_lt_one_left (lt_of_lt_of_le zero_lt_one hz)
          (valuation_algebraMap_lt_one_of_irreducible hπ)
    _ ≤ valuation L z ^ Nat.card 𝓀[K] := le_self_pow₀ hz (by omega)
end GroundTheory.LocalField.FormalGroup
