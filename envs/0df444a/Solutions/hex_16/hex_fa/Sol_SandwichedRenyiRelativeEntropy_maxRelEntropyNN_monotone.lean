-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.maxRelEntropyNN_monotone
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:44:35.326485+00:00
-- url     : https://prove2.me/submissions/b1b49cb2-450f-4492-ab97-a337d938ba7d

import Definitions.hex_c8.hex_a6.Def_Quantum_QuantumEntropy_SandwichedRenyi_MaxRelativeEntropy_Defs
import Definitions.hex_80.hex_d8.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Monotonicity
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_6f.hex_8a.Def_Quantum_QuantumEntropy_SandwichedRenyi_MaxRelativeEntropy_Monotonicity
import Theorems.hex_59.hex_32.Thm_SandwichedRenyiRelativeEntropy_maxRelEntropyNN_eq_log_sInf
import Theorems.hex_f9.hex_96.Thm_SandwichedRenyiRelativeEntropy_bddBelow_maxRelSet
import Theorems.hex_b7.hex_3e.Thm_SandwichedRenyiRelativeEntropy_cptp_toFun_ne_zero
import Theorems.hex_e1.hex_be.Thm_SandwichedRenyiRelativeEntropy_maxRelSet_subset_of_cptp
import Theorems.hex_03.hex_82.Thm_SandwichedRenyiRelativeEntropy_maxRelSet_zero_left
import Theorems.hex_6d.hex_38.Thm_SandwichedRenyiRelativeEntropy_nonneg_le_smul_of_suppLE
import Theorems.hex_f9.hex_9c.Thm_SandwichedRenyiRelativeEntropy_sInf_maxRelSet_pos
import Theorems.hex_a0.hex_a8.Thm_SandwichedRenyiRelativeEntropy_supportLE_map_of_cptp


set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution
    {𝒦 : Type u} [Qudit 𝒦] [Nontrivial 𝒦]
    (Φ : CPTP ℋ 𝒦)
    {ρ σ : L ℋ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) :
    maxRelEntropyNN (Φ.toFun ρ)
      (Φ.toFun σ) ≤ maxRelEntropyNN ρ σ := by
  by_cases hsupp : SupportLE ρ σ
  · -- support condition holds on both sides
    have hΦsupp := supportLE_map_of_cptp Φ hρ hσ hsupp
    have hΦρ : 0 ≤ Φ.toFun ρ := map_nonneg Φ.toCompletelyPositiveMap hρ
    have hΦσ : 0 ≤ Φ.toFun σ := map_nonneg Φ.toCompletelyPositiveMap hσ
    rw [maxRelEntropyNN_eq_log_sInf hΦρ hΦσ hΦsupp, maxRelEntropyNN_eq_log_sInf hρ hσ hsupp,
      EReal.coe_le_coe_iff]
    by_cases hρ0 : ρ = 0
    · -- both infima are `0`, both logs are `0`
      have hΦρ0 : Φ.toFun ρ = 0 := by
        change Φ.toLinearMap ρ = 0
        rw [hρ0, map_zero]
      rw [hΦρ0, hρ0, maxRelSet_zero_left hΦσ, maxRelSet_zero_left hσ]
    · -- ρ ≠ 0: both infima positive, use subset + log monotonicity
      have hΦρ0 : Φ.toFun ρ ≠ 0 :=
        cptp_toFun_ne_zero Φ hρ hρ0
      have h_sub : maxRelSet ρ σ ⊆ maxRelSet
          (Φ.toFun ρ)
          (Φ.toFun σ) :=
        maxRelSet_subset_of_cptp Φ
      have h_ne : (maxRelSet ρ σ).Nonempty := by
        obtain ⟨lam, hlam_pos, hlam_le⟩ := nonneg_le_smul_of_suppLE hρ hσ hsupp
        exact ⟨lam, hlam_pos.le, hlam_le⟩
      have h_inf_le : sInf (maxRelSet (Φ.toFun ρ)
          (Φ.toFun σ)) ≤ sInf (maxRelSet ρ σ) :=
        csInf_le_csInf (bddBelow_maxRelSet _ _) h_ne h_sub
      have h_pos_Φ : 0 < sInf (maxRelSet
          (Φ.toFun ρ)
          (Φ.toFun σ)) :=
        sInf_maxRelSet_pos hΦρ hΦσ hΦρ0 hΦsupp
      exact Real.log_le_log h_pos_Φ h_inf_le
  · -- support fails: RHS is ⊤
    have h_RHS : maxRelEntropyNN ρ σ = (⊤ : EReal) := by
      unfold maxRelEntropyNN; rw [if_neg hsupp]
    rw [h_RHS]; exact le_top
end SandwichedRenyiRelativeEntropy
