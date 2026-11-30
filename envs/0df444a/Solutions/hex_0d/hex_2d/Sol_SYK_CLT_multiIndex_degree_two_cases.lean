-- Prove2me | solution 1 for SYK.CLT.multiIndex_degree_two_cases
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:13:13.137984+00:00
-- url     : https://prove2.me/submissions/c4eda427-3567-47b3-b0eb-8626fe8208b1

module
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Definitions.hex_bc.hex_74.Def_SYK_CLT_Chaos_CliffordSignParity
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
public import Definitions.hex_7b.hex_6f.Def_SYK_CLT_Chaos_PartitionSymmetry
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
private theorem multiIndex_eq_single_of_degree_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → ℕ) (hdegree : ∑ I, α I = 1) :
    ∃ I, α = Pi.single I 1 := by
  classical
  let d : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm α
  have hd : d.sum (fun _ n => n) = 1 := by
    calc
      d.sum (fun _ n => n) = ∑ I, d I := by
        rw [Finsupp.sum_fintype _ _ fun _ => rfl]
      _ = ∑ I, α I := by simp [d]
      _ = 1 := hdegree
  obtain ⟨I, hI⟩ := (Finsupp.sum_eq_one_iff d).mp hd
  refine ⟨I, ?_⟩
  funext J
  have h := congrArg (fun e : ι →₀ ℕ => e J) hI
  simpa [d, Finsupp.single_apply, Pi.single_apply, eq_comm] using h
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
theorem _root_.solution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → ℕ) (hdegree : ∑ I, α I = 2) :
    (∃ I, α = Pi.single I 2) ∨
      (∃ I J, I ≠ J ∧ α = Pi.single I 1 + Pi.single J 1) := by
  classical
  have hex : ∃ I, 0 < α I := by
    by_contra h
    push Not at h
    have hzero : ∀ I, α I = 0 := fun I => Nat.eq_zero_of_le_zero (h I)
    simp [hzero] at hdegree
  obtain ⟨I, hIpos⟩ := hex
  have hsplit : (∑ J ∈ (Finset.univ.erase I), α J) + α I = 2 := by
    simpa only [hdegree] using (Finset.sum_erase_add Finset.univ α (Finset.mem_univ I))
  by_cases hI2 : α I = 2
  · left
    refine ⟨I, ?_⟩
    have hrest : ∀ J, J ≠ I → α J = 0 := by
      intro J hJI
      have hmem : J ∈ Finset.univ.erase I := by simp [hJI]
      have hle := Finset.single_le_sum (fun K _ => Nat.zero_le (α K)) hmem
      omega
    funext J
    by_cases hJI : J = I
    · subst J
      simp [hI2]
    · simp [hJI, hrest J hJI]
  · right
    have hI1 : α I = 1 := by omega
    let δ : ι → ℕ := fun J => if J = I then 0 else α J
    have hδsum : ∑ J, δ J = 1 := by
      calc
        (∑ J, δ J) = (∑ J ∈ Finset.univ.erase I, δ J) + δ I :=
          (Finset.sum_erase_add Finset.univ δ (Finset.mem_univ I)).symm
        _ = (∑ J ∈ Finset.univ.erase I, α J) := by
          simp only [δ, if_pos rfl, add_zero]
          apply Finset.sum_congr rfl
          intro J hJ
          simp [Finset.mem_erase.mp hJ |>.1]
        _ = 1 := by omega
    obtain ⟨J, hδ⟩ := multiIndex_eq_single_of_degree_one δ hδsum
    have hJI : I ≠ J := by
      intro h
      subst J
      have := congrFun hδ I
      simp [δ] at this
    refine ⟨I, J, hJI, ?_⟩
    funext K
    have hδK := congrFun hδ K
    by_cases hKI : K = I
    · subst K
      simp [hI1, hJI, δ] at hδK ⊢
    · simp only [hKI, ↓reduceIte, Pi.add_apply, ne_eq, not_false_eq_true, Pi.single_eq_of_ne,
        zero_add, δ] at hδK ⊢
      exact hδK
end SYK.CLT
