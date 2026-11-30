-- Prove2me | solution 1 for GlobalTheory.LocIndex.padicValNat_relIndex_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:05:35.985826+00:00
-- url     : https://prove2.me/submissions/1e0faa94-6ea5-4a41-84ae-243f14e211b9

import Mathlib
import Definitions.hex_67.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPart
import Definitions.hex_58.hex_8a.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_DegStB
import Definitions.hex_f6.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticePadicGradingCompare

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.LieHt GlobalTheory.LieRead Module
open GlobalTheory GlobalTheory.LocIndex
namespace GlobalTheory.LocIndex
theorem _root_.solution {G : Type*} [AddCommGroup G] (p : ℕ) [Fact p.Prime]
    {H E : AddSubgroup G} {s : ℕ} (hs : ¬ p ∣ s) (hE : ∀ v ∈ E, s • v ∈ H) :
    padicValNat p (H.relIndex E) = 0 := by
  by_cases h0 : H.relIndex E = 0
  · rw [h0, padicValNat.zero]
  apply padicValNat.eq_zero_of_not_dvd
  intro hdvd
  have hfi : (H.addSubgroupOf E).FiniteIndex := ⟨h0⟩
  have : Finite (E ⧸ H.addSubgroupOf E) := AddSubgroup.finite_quotient_of_finiteIndex
  have hdvd' : p ∣ Nat.card (E ⧸ H.addSubgroupOf E) := hdvd
  obtain ⟨q, hq⟩ := exists_prime_addOrderOf_dvd_card' p hdvd'
  induction q using QuotientAddGroup.induction_on with
  | H v =>
    have hz : s • (QuotientAddGroup.mk v : E ⧸ H.addSubgroupOf E) = 0 := by
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
      exact hE v v.2
    have := addOrderOf_dvd_of_nsmul_eq_zero hz
    rw [hq] at this
    exact hs this
end GlobalTheory.LocIndex
