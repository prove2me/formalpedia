-- Prove2me | solution 1 for GroundTheory.ProfCoh.CyclotomicLayer.dvd_natCard_of_forall_pow_dvd_orderOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:59:59.574231+00:00
-- url     : https://prove2.me/submissions/4aad7c1c-bf7b-4c78-af1f-2d362067c170

import Mathlib
import Definitions.hex_56.hex_35.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalDegrees_Layers
import Definitions.hex_78.hex_85.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalDegrees_Decomposition
import Definitions.hex_1d.hex_d4.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Finite
import Definitions.hex_13.hex_b0.Def_GroundTheory_GlobalFields_CompletionAtPlace_Galois
import Definitions.hex_f9.hex_f0.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalDegrees
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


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
  FiniteSubfield IsDedekindDomain
open scoped GroundTheory.LocalField.Abstract Pointwise GroundTheory.Global.SemiLocal
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.ProfCoh.CyclotomicLayer
namespace GroundTheory.ProfCoh.CyclotomicLayer
theorem _root_.solution {G : Type*} [Group G] [Finite G] (A : Subgroup G)
    {m : ℕ} (hm : m ≠ 0)
    (h : ∀ q : ℕ, q.Prime → q ∣ m → ∃ y ∈ A, q ^ m.factorization q ∣ orderOf y) :
    m ∣ Nat.card A := by
  have hA : Nat.card A ≠ 0 := Nat.card_pos.ne'
  refine (Nat.factorization_prime_le_iff_dvd hm hA).1 fun q hq => ?_
  by_cases hqm : q ∣ m
  · obtain ⟨y, hy, hdvd⟩ := h q hq hqm
    have h1 : orderOf y ∣ Nat.card A := by
      have := orderOf_dvd_natCard (⟨y, hy⟩ : A)
      rwa [Subgroup.orderOf_mk] at this
    exact (hq.pow_dvd_iff_le_factorization hA).1 (hdvd.trans h1)
  · rw [Nat.factorization_eq_zero_of_not_dvd hqm]
    exact Nat.zero_le _
end GroundTheory.ProfCoh.CyclotomicLayer
