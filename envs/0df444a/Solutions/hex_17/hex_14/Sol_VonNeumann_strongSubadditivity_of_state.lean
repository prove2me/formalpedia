-- Prove2me | solution 1 for VonNeumann.strongSubadditivity_of_state
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T03:56:49.147675+00:00
-- url     : https://prove2.me/submissions/c300acb7-7247-4068-9d79-546058b6903f

import Definitions.hex_97.hex_13.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteTensor
import Definitions.hex_85.hex_b4.Def_Quantum_QuantumEntropy_VonNeumann_StateTensor
import Definitions.hex_56.hex_f5.Def_Quantum_QuantumEntropy_VonNeumann_PartialTraceThirdCPTP
import Definitions.hex_7e.hex_79.Def_Quantum_QuantumEntropy_UmegakiDPI_NonNegLift
import Definitions.hex_22.hex_9b.Def_Quantum_QuantumEntropy_VonNeumann_SSA
import Theorems.hex_2f.hex_c4.Thm_VonNeumann_tendsto_vonNeumannEntropy_faithful_mix
import Theorems.hex_fa.hex_9d.Thm_VonNeumann_faithful_mix_mem_pdSetLM
import Theorems.hex_78.hex_c1.Thm_VonNeumann_faithful_mix_trace_one
import Theorems.hex_f1.hex_fd.Thm_VonNeumann_traceOutRight_faithful_mix
import Theorems.hex_50.hex_64.Thm_VonNeumann_traceOutLeft_faithful_mix
import Theorems.hex_fb.hex_d5.Thm_VonNeumann_strongSubadditivity
import Theorems.hex_40.hex_c3.Thm_HaarUnitaryCLM_traceOutLeft_toLinearMap
import Theorems.hex_c5.hex_8e.Thm_HaarUnitaryCLM_traceOutRight_toLinearMap
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
import Theorems.hex_0e.hex_58.Thm_QuantumChannel_CPTP_traceOutLeft_toFun
import Theorems.hex_0a.hex_ca.Thm_QuantumChannel_CPTP_traceOutThird_toFun
import Theorems.hex_28.hex_10.Thm_QuantumChannel_traceOutRight_le_traceOutRight
import Theorems.hex_67.hex_a3.Thm_SandwichedRenyiRelativeEntropy_nonneg_of_pdSetLM
import Theorems.hex_b3.hex_8a.Thm_VonNeumann_traceOutRight_map
attribute [local simp] HaarUnitaryCLM.traceOutLeft_toLinearMap
attribute [local simp] HaarUnitaryCLM.traceOutRight_toLinearMap
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockOp_star
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero
attribute [local simp] QuantumChannel.CPTP.traceOutLeft_toFun
attribute [local simp] QuantumChannel.CPTP.traceOutThird_toFun


section
namespace VonNeumann
open QuantumState QuantumChannel TensorProduct
open GeneralizedPerspectiveFunction SandwichedRenyiRelativeEntropy
open scoped ComplexOrder Topology
universe u
section LinearMapCarrier
variable {ℋ₁ ℋ₂ ℋ₃ : Type u} [Qudit ℋ₁] [Qudit ℋ₂] [Qudit ℋ₃]
end LinearMapCarrier
section CLMCarrier
variable {ℋ₁ ℋ₂ ℋ₃ : Type u} [Qudit ℋ₁] [Qudit ℋ₂] [Qudit ℋ₃]
end CLMCarrier
section PdSetBridge
variable {ℋ : Type u} [Qudit ℋ]
end PdSetBridge
section FaithfulClosure
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
end FaithfulClosure
section MarginalFaithfulMix
variable {ℋ₁ ℋ₂ : Type u} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ℋ₃ : Type u} [Qudit ℋ₃]
private lemma traceOutThird_faithful_mix
    (ρ : L (ℋ₁ ⊗[ℂ] (ℋ₂ ⊗[ℂ] ℋ₃))) (c lam : ℝ) :
    traceOutThird
        (((1 - lam : ℝ) : ℂ) • ρ + ((lam * c : ℝ) : ℂ) • 1) =
      ((1 - lam : ℝ) : ℂ) • traceOutThird ρ +
        ((lam * (c * (Module.finrank ℂ ℋ₃ : ℝ)) : ℝ) : ℂ) • 1 := by
  rw [map_add, map_smul, map_smul]
  have hone : traceOutThird (1 : L (ℋ₁ ⊗[ℂ] (ℋ₂ ⊗[ℂ] ℋ₃))) =
      ((Module.finrank ℂ ℋ₃ : ℂ)) • (1 : L (ℋ₁ ⊗[ℂ] ℋ₂)) := by
    unfold traceOutThird
    rw [LinearMap.comp_apply]
    have hconj : conjugateEnd (TensorProduct.assoc ℂ ℋ₁ ℋ₂ ℋ₃).symm
        (1 : L (ℋ₁ ⊗[ℂ] (ℋ₂ ⊗[ℂ] ℋ₃))) =
        (1 : L ((ℋ₁ ⊗[ℂ] ℋ₂) ⊗[ℂ] ℋ₃)) := by
      ext x
      simp [conjugateEnd]
    rw [hconj, ← TensorProduct.map_one, traceOutRight_map,
      LinearMap.trace_one]
  rw [hone, smul_smul]
  congr 1
  push_cast
  ring_nf
end MarginalFaithfulMix
section SSA
variable {ℋA ℋB ℋC : Type u} [Qudit ℋA] [Qudit ℋB] [Qudit ℋC]
variable [Nontrivial ℋA] [Nontrivial ℋB] [Nontrivial ℋC]
end SSA
end VonNeumann
end

set_option autoImplicit true
open VonNeumann
open QuantumState QuantumChannel TensorProduct
open GeneralizedPerspectiveFunction SandwichedRenyiRelativeEntropy
open scoped ComplexOrder Topology
universe u
variable {ℋA ℋB ℋC : Type u} [Qudit ℋA] [Qudit ℋB] [Qudit ℋC]
variable [Nontrivial ℋA] [Nontrivial ℋB] [Nontrivial ℋC]
namespace VonNeumann
theorem _root_.solution
    (ρ : L (ℋA ⊗[ℂ] (ℋB ⊗[ℂ] ℋC)))
    (hρ : 0 ≤ ρ)
    (hTr : Tr ρ = 1) :
    vonNeumannEntropy ρ +
        vonNeumannEntropy
          (QuantumChannel.traceOutRight (QuantumChannel.traceOutLeft ρ)) ≤
      vonNeumannEntropy (QuantumChannel.traceOutThird ρ) +
        vonNeumannEntropy (QuantumChannel.traceOutLeft ρ) := by
  have hA : (0 : L ℋA) ≤ QuantumChannel.traceOutRight ρ := by
    simpa using traceOutRight_le_traceOutRight hρ
  have hBC : (0 : L (ℋB ⊗[ℂ] ℋC)) ≤
      QuantumChannel.traceOutLeft ρ := by
    rw [← CPTP.traceOutLeft_toFun (ℋ₁ := ℋA) (ℋ₂ := ℋB ⊗[ℂ] ℋC)]
    exact map_nonneg
      (CPTP.traceOutLeft ℋA (ℋB ⊗[ℂ] ℋC)).toCompletelyPositiveMap hρ
  have hAB : (0 : L (ℋA ⊗[ℂ] ℋB)) ≤
      QuantumChannel.traceOutThird ρ := by
    rw [← CPTP.traceOutThird_toFun (ℋ₁ := ℋA) (ℋ₂ := ℋB) (ℋ₃ := ℋC)]
    exact map_nonneg
      (CPTP.traceOutThird ℋA ℋB ℋC).toCompletelyPositiveMap hρ
  have hB : (0 : L ℋB) ≤
      QuantumChannel.traceOutRight (QuantumChannel.traceOutLeft ρ) := by
    simpa using traceOutRight_le_traceOutRight hBC
  let cABC : ℝ :=
    (Module.finrank ℂ (ℋA ⊗[ℂ] (ℋB ⊗[ℂ] ℋC)) : ℝ)⁻¹
  let cA : ℝ := cABC * (Module.finrank ℂ (ℋB ⊗[ℂ] ℋC) : ℝ)
  let cBC : ℝ := cABC * (Module.finrank ℂ ℋA : ℝ)
  let cAB : ℝ := cABC * (Module.finrank ℂ ℋC : ℝ)
  let cB : ℝ := cBC * (Module.finrank ℂ ℋC : ℝ)
  let ρε : ℝ → L (ℋA ⊗[ℂ] (ℋB ⊗[ℂ] ℋC)) := fun lam =>
    ((1 - lam : ℝ) : ℂ) • ρ + ((lam * cABC : ℝ) : ℂ) • 1
  have hcABC : 0 < cABC := by
    dsimp [cABC]
    exact inv_pos.mpr (by exact_mod_cast
      (Module.finrank_pos (R := ℂ)
        (M := ℋA ⊗[ℂ] (ℋB ⊗[ℂ] ℋC))))
  have hcA : 0 < cA :=
    mul_pos hcABC (by exact_mod_cast Module.finrank_pos)
  have hcBC : 0 < cBC :=
    mul_pos hcABC (by exact_mod_cast Module.finrank_pos)
  have hcAB : 0 < cAB :=
    mul_pos hcABC (by exact_mod_cast Module.finrank_pos)
  have hcB : 0 < cB :=
    mul_pos hcBC (by exact_mod_cast Module.finrank_pos)
  have hρε_nonneg (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
      0 ≤ ρε lam :=
    nonneg_of_pdSetLM
      (faithful_mix_mem_pdSetLM hρ hcABC hlam0 hlam1)
  have hcABC_dim : cABC *
      (Module.finrank ℂ (ℋA ⊗[ℂ] (ℋB ⊗[ℂ] ℋC)) : ℝ) = 1 := by
    dsimp [cABC]
    exact inv_mul_cancel₀ (by exact_mod_cast
      (Module.finrank_pos (R := ℂ)
        (M := ℋA ⊗[ℂ] (ℋB ⊗[ℂ] ℋC))).ne')
  have hρε_trace (lam : ℝ) :
      Tr (ρε lam) = 1 := by
    simpa only [ρε] using
      faithful_mix_trace_one (ρ := ρ) hTr hcABC_dim lam
  have hSSA : ∀ᶠ lam : ℝ in 𝓝[>] (0 : ℝ),
      vonNeumannEntropy (ρε lam) +
          vonNeumannEntropy (QuantumChannel.traceOutRight
            (QuantumChannel.traceOutLeft (ρε lam))) ≤
        vonNeumannEntropy (QuantumChannel.traceOutThird (ρε lam)) +
          vonNeumannEntropy (QuantumChannel.traceOutLeft (ρε lam)) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with lam hlam0 hlam1
    apply strongSubadditivity (ρε lam)
      (hρε_nonneg lam hlam0 hlam1.le) (hρε_trace lam)
    · change QuantumChannel.traceOutRight
        (((1 - lam : ℝ) : ℂ) • ρ +
          ((lam * cABC : ℝ) : ℂ) • 1) ∈ pdSetLM
      rw [traceOutRight_faithful_mix]
      exact faithful_mix_mem_pdSetLM hA hcA hlam0 hlam1.le
    · change QuantumChannel.traceOutLeft
        (((1 - lam : ℝ) : ℂ) • ρ +
          ((lam * cABC : ℝ) : ℂ) • 1) ∈ pdSetLM
      rw [traceOutLeft_faithful_mix]
      exact faithful_mix_mem_pdSetLM hBC hcBC hlam0 hlam1.le
  have hρ_lim : Filter.Tendsto
      (fun lam : ℝ => vonNeumannEntropy (ρε lam))
      (𝓝[>] (0 : ℝ)) (𝓝 (vonNeumannEntropy ρ)) := by
    simpa only [ρε] using
      (tendsto_vonNeumannEntropy_faithful_mix hρ hcABC)
  have hBC_lim : Filter.Tendsto
      (fun lam : ℝ => vonNeumannEntropy
        (QuantumChannel.traceOutLeft (ρε lam)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (vonNeumannEntropy (QuantumChannel.traceOutLeft ρ))) := by
    simpa only [ρε, cBC, traceOutLeft_faithful_mix] using
      (tendsto_vonNeumannEntropy_faithful_mix hBC hcBC)
  have hAB_lim : Filter.Tendsto
      (fun lam : ℝ => vonNeumannEntropy (QuantumChannel.traceOutThird (ρε lam)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (vonNeumannEntropy (QuantumChannel.traceOutThird ρ))) := by
    simpa only [ρε, cAB, traceOutThird_faithful_mix] using
      (tendsto_vonNeumannEntropy_faithful_mix hAB hcAB)
  have hB_lim : Filter.Tendsto
      (fun lam : ℝ => vonNeumannEntropy
        (QuantumChannel.traceOutRight
          (QuantumChannel.traceOutLeft (ρε lam))))
      (𝓝[>] (0 : ℝ))
      (𝓝 (vonNeumannEntropy
        (QuantumChannel.traceOutRight
          (QuantumChannel.traceOutLeft ρ)))) := by
    simpa only [ρε, cBC, cB, traceOutLeft_faithful_mix,
      traceOutRight_faithful_mix] using
      (tendsto_vonNeumannEntropy_faithful_mix hB hcB)
  haveI : (𝓝[>] (0 : ℝ)).NeBot :=
    nhdsWithin_Ioi_neBot (le_refl 0)
  exact le_of_tendsto_of_tendsto
    (hρ_lim.add hB_lim) (hAB_lim.add hBC_lim) hSSA
end VonNeumann
