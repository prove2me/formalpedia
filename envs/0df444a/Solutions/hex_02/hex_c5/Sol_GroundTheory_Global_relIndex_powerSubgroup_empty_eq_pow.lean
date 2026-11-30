-- Prove2me | solution 1 for GroundTheory.Global.relIndex_powerSubgroup_empty_eq_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:11:59.319312+00:00
-- url     : https://prove2.me/submissions/7012e274-7dd0-4a0f-a24e-d3e59e2746e5

import Mathlib
import Definitions.hex_08.hex_b6.Def_GroundTheory_GlobalFields_ExistenceTheorem_PowerIndex
import Definitions.hex_f4.hex_c5.Def_GroundTheory_GlobalFields_ExistenceTheorem_LocalPowers
import Definitions.hex_a1.hex_ac.Def_GroundTheory_GlobalFields_IdeleGroups_IndexFormula
import Definitions.hex_04.hex_de.Def_GroundTheory_GlobalFields_IdeleGroups_IndexProductFormula
import Definitions.hex_7a.hex_0d.Def_GroundTheory_GlobalFields_IdeleGroups_LocalConditionIndex
import Definitions.hex_68.hex_e6.Def_GroundTheory_GlobalFields_ExistenceTheorem_IndexRangePowMonoidHomAdicCompletionMulNorm
import Theorems.hex_e2.hex_6a.Thm_GroundTheory_Global_index_range_powMonoidHom_adicCompletion_mul_norm
import Theorems.hex_8f.hex_8b.Thm_GroundTheory_Global_index_range_powMonoidHom_infinitePlaceCompletion_mul_norm
import Theorems.hex_74.hex_db.Thm_GroundTheory_Global_IdeleGroup_relIndex_powerSubgroup_empty
import Theorems.hex_1c.hex_7a.Thm_GroundTheory_Global_prod_norm_natCast_mul_prod_infinitePlace


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n]
namespace GroundTheory.Global
theorem _root_.solution (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ v : HeightOneSpectrum (𝓞 K), (n : 𝓞 K) ∈ v.asIdeal → v ∈ S) :
    (powerSubgroup n (S : Set (HeightOneSpectrum (𝓞 K))) ∅).relIndex
        (sIdeles (S : Set (HeightOneSpectrum (𝓞 K)))) =
      n ^ (2 * (S.card + Fintype.card (InfinitePlace K))) := by
  have hpf := prod_norm_natCast_mul_prod_infinitePlace (K := K) (NeZero.ne n) S hS
  apply Nat.cast_injective (R := ℝ)
  rw [relIndex_powerSubgroup_empty]
  push_cast
  have key : ((∏ v ∈ S, ((powMonoidHom n : (v.adicCompletion K)ˣ →* _).range.index : ℝ)) *
      ∏ w : InfinitePlace K, ((powMonoidHom n : (w.Completion)ˣ →* _).range.index : ℝ)) *
      ((∏ v ∈ S, ‖(n : v.adicCompletion K)‖) *
        ∏ w : InfinitePlace K, ‖(n : w.Completion)‖ ^ w.mult) =
      (n : ℝ) ^ (2 * (S.card + Fintype.card (InfinitePlace K))) := by
    rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    simp_rw [index_range_powMonoidHom_adicCompletion_mul_norm,
      index_range_powMonoidHom_infinitePlaceCompletion_mul_norm]
    rw [Finset.prod_const, Finset.prod_const, Finset.card_univ, ← pow_mul, ← pow_mul, ← pow_add,
      mul_add]
  rwa [hpf, mul_one] at key
end GroundTheory.Global
