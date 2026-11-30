-- Prove2me | solution 1 for SYK.CLT.Setting.inner_offDiagonal_secondChaos_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:13:24.434702+00:00
-- url     : https://prove2.me/submissions/970db1ad-ff5b-4612-9b29-4f17ef040bbc

module
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Definitions.hex_bc.hex_74.Def_SYK_CLT_Chaos_CliffordSignParity
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
public import Definitions.hex_7b.hex_6f.Def_SYK_CLT_Chaos_PartitionSymmetry
public import Theorems.hex_ad.hex_6f.Thm_SYK_CLT_Setting_inner_hermiteLp_ZGaussianLp_eq_zero
public import Theorems.hex_ff.hex_9d.Thm_SYK_CLT_Setting_Y_zero
public import Theorems.hex_b5.hex_f6.Thm_SYK_CLT_Setting_logFluctuation_zero
public import Theorems.hex_22.hex_81.Thm_SYK_CLT_Setting_meanLogZ_zero
public import Theorems.hex_f0.hex_15.Thm_SYK_CLT_Setting_meanZ_zero
public import Theorems.hex_eb.hex_e8.Thm_SYK_CLT_Setting_relativeFluctuation_zero
public import Theorems.hex_a7.hex_cc.Thm_SYK_CLT_Setting_varianceZ_zero
public import Theorems.hex_29.hex_82.Thm_SYK_CLT_partitionFunction_zero
public import Theorems.hex_48.hex_50.Thm_SYK_CLT_realPartitionFunction_zero
public import Theorems.hex_4c.hex_29.Thm_SYK_CLT_realPartitionFunction_zero_coupling
public import Theorems.hex_80.hex_c4.Thm_SYK_gibbsOperator_zero
public import Theorems.hex_cf.hex_27.Thm_SYK_length_orderedIndices
public import Theorems.hex_c4.hex_2e.Thm_SYK_normalizedHamiltonian_zero
public import Theorems.hex_71.hex_ee.Thm_SYK_normalizedTrace_one
public import Theorems.hex_63.hex_2c.Thm_SYK_partitionFunction_zero
public import Theorems.hex_5d.hex_7b.Thm_SYK_standardGaussianMeasure_eq_onEuclidean
attribute [local simp] SYK.CLT.Setting.Y_zero
attribute [local simp] SYK.CLT.Setting.logFluctuation_zero
attribute [local simp] SYK.CLT.Setting.meanLogZ_zero
attribute [local simp] SYK.CLT.Setting.meanZ_zero
attribute [local simp] SYK.CLT.Setting.relativeFluctuation_zero
attribute [local simp] SYK.CLT.Setting.varianceZ_zero
attribute [local simp] SYK.CLT.partitionFunction_zero
attribute [local simp] SYK.CLT.realPartitionFunction_zero
attribute [local simp] SYK.CLT.realPartitionFunction_zero_coupling
attribute [local simp] SYK.gibbsOperator_zero
attribute [local simp] SYK.length_orderedIndices
attribute [local simp] SYK.normalizedHamiltonian_zero
attribute [local simp] SYK.normalizedTrace_one
attribute [local simp] SYK.partitionFunction_zero
attribute [local simp] SYK.standardGaussianMeasure_eq_onEuclidean


section
public section
open MeasureTheory
open scoped InnerProductSpace
open SYK.GaussianChaos
namespace SYK.CLT
private theorem odd_multiIndex_two_distinct {N q : ℕ} (I J : InteractionIndex N q)
    (hIJ : I ≠ J) :
    IsOddMultiIndex (Pi.single I 1 + Pi.single J 1) := by
  classical
  have hex : ∃ x, x ∈ I.1 ∧ x ∉ J.1 := by
    by_contra h
    apply hIJ
    apply Subtype.ext
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      by_contra hxJ
      exact h ⟨x, hx, hxJ⟩
    · rw [I.2, J.2]
  obtain ⟨x, hxI, hxJ⟩ := hex
  let α : InteractionIndex N q → ℕ := Pi.single I 1 + Pi.single J 1
  intro heven
  have hsum : (∑ K with x ∈ K.1, α K) = 1 := by
    simp [α, Finset.sum_add_distrib, hxI, hxJ]
  have := heven x
  change Even (∑ K with x ∈ K.1, α K) at this
  simp [hsum] at this
end SYK.CLT
end
end

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory
open scoped InnerProductSpace
open SYK.GaussianChaos
open SYK SYK.CLT
namespace SYK.CLT
namespace Setting
theorem _root_.solution {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ) (I J : InteractionIndex (S.N n) q) (hIJ : I ≠ J) :
    ⟪hermiteLp (Pi.single I 1 + Pi.single J 1), S.YGaussianLp β n⟫_ℝ = 0 := by
  rw [Setting.YGaussianLp, inner_smul_right,
    S.inner_hermiteLp_ZGaussianLp_eq_zero β n _ (odd_multiIndex_two_distinct I J hIJ)]
  simp
end Setting
end SYK.CLT
