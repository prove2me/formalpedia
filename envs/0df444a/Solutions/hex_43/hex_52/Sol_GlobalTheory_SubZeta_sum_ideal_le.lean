-- Prove2me | solution 1 for GlobalTheory.SubZeta.sum_ideal_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:21:33.463826+00:00
-- url     : https://prove2.me/submissions/adc2a6ef-70eb-46c8-a1a2-7c4850f6b5db

import Mathlib
import Definitions.hex_8d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumSublatticeIndexRpowLeSolomon
import Theorems.hex_0e.hex_14.Thm_GlobalTheory_SubZeta_index_span_pow
import Theorems.hex_70.hex_eb.Thm_GlobalTheory_SubZeta_infinite_of_dvr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.SubZeta
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace GlobalTheory.SubZeta
theorem _root_.solution [Finite (IsLocalRing.ResidueField O)] (σ : ℝ) (hσ : 0 < σ) (D : Finset (Ideal O))
    (hD : ∀ I ∈ D, I.toAddSubgroup.index ≠ 0) :
    ∑ I ∈ D, (I.toAddSubgroup.index : ℝ) ^ (-σ) ≤
      (1 - (Nat.card (IsLocalRing.ResidueField O) : ℝ) ^ (-σ))⁻¹ := by
  classical
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hq : (1 : ℝ) < (Nat.card (IsLocalRing.ResidueField O) : ℝ) := by
    exact_mod_cast Finite.one_lt_card
  have hne : ∀ I ∈ D, I ≠ ⊥ := by
    intro I hI h
    apply hD I hI
    rw [h, Submodule.bot_toAddSubgroup, AddSubgroup.index_bot]
    haveI := infinite_of_dvr (O := O)
    exact Nat.card_eq_zero_of_infinite
  choose! e he using fun I hI => IsDiscreteValuationRing.ideal_eq_span_pow_irreducible (hne I hI) hϖ
  have hinj : Set.InjOn e D := fun I hI J hJ h => by rw [he I hI, he J hJ, h]
  set q : ℝ := (Nat.card (IsLocalRing.ResidueField O) : ℝ) with hqdef
  have hq0 : 0 < q := by linarith
  have hval : ∀ I ∈ D, (I.toAddSubgroup.index : ℝ) ^ (-σ) = (q ^ (-σ)) ^ e I := by
    intro I hI
    have hidx : I.toAddSubgroup.index = Nat.card (IsLocalRing.ResidueField O) ^ e I := by
      conv_lhs => rw [he I hI]
      exact index_span_pow hϖ _
    rw [hidx, Nat.cast_pow, ← hqdef, ← Real.rpow_natCast q, ← Real.rpow_mul hq0.le,
      ← Real.rpow_natCast (q ^ (-σ)), ← Real.rpow_mul hq0.le, mul_comm]
  rw [Finset.sum_congr rfl hval, ← Finset.sum_image (f := fun n : ℕ => (q ^ (-σ)) ^ n) hinj]
  have hx0 : 0 ≤ q ^ (-σ) := (Real.rpow_pos_of_pos hq0 _).le
  have hx1 : q ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  rw [← tsum_geometric_of_lt_one hx0 hx1]
  exact Summable.sum_le_tsum _ (fun i _ => pow_nonneg hx0 i) (summable_geometric_of_lt_one hx0 hx1)
end GlobalTheory.SubZeta
