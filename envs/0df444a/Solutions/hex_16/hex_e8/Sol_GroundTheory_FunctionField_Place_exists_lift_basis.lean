-- Prove2me | solution 1 for GroundTheory.FunctionField.Place.exists_lift_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:46:42.709627+00:00
-- url     : https://prove2.me/submissions/2ced7dc4-a8ca-43e3-af38-5d48beb4d521

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_a9.hex_fa.Def_GroundTheory_FunctionField_Approximation
import Definitions.hex_0a.hex_a5.Def_GroundTheory_FunctionField_ValuationAevalSubCoeffZeroLe
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_fa.hex_38.Thm_GroundTheory_FunctionField_Place_valuation_le_one_iff
import Theorems.hex_08.hex_05.Thm_GroundTheory_FunctionField_Place_valuation_lt_one_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.FunctionField
open Polynomial
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
open GroundTheory.FunctionField.Place
variable [IsFunctionField k K]
namespace GroundTheory.FunctionField.Place
theorem _root_.solution (v : Place k K) :
    ∃ s : Fin v.deg → K, (∀ α, v.valuation (s α) ≤ 1) ∧
      ∀ d : Fin v.deg → k, v.valuation (∑ α, algebraMap k K (d α) * s α) < 1 → d = 0 := by
  let b : Module.Basis (Fin v.deg) k v.ResidueField := Module.finBasisOfFinrankEq k v.ResidueField
    (rfl : Module.finrank k v.ResidueField = v.deg)
  choose s' hs' using fun α : Fin v.deg => IsLocalRing.residue_surjective (b α)
  refine ⟨fun α => (s' α : K), fun α => (v.valuation_le_one_iff _).2 (s' α).2, fun d hd => ?_⟩
  have hmem : (∑ α, algebraMap k K (d α) * (s' α : K)) =
      ((∑ α, algebraMap k v.ring (d α) * s' α : v.ring) : K) := by
    simp
  rw [hmem, v.valuation_lt_one_iff, ← ValuationSubring.valuation_lt_one_iff,
    ← IsLocalRing.residue_eq_zero_iff, map_sum] at hd
  have h : ∑ α, d α • b α = 0 := by
    rw [← hd]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_mul, hs', Algebra.smul_def, IsScalarTower.algebraMap_apply k v.ring v.ResidueField,
      IsLocalRing.ResidueField.algebraMap_eq]
  exact funext fun α => Fintype.linearIndependent_iff.1 b.linearIndependent d h α
end GroundTheory.FunctionField.Place
