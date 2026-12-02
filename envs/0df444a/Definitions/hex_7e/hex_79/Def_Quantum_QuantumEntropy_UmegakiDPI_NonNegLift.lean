-- Prove2me | Definitions.hex_7e.hex_79.Def_Quantum_QuantumEntropy_UmegakiDPI_NonNegLift
-- name    : Quantum_QuantumEntropy_UmegakiDPI_NonNegLift
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T03:50:33.353175+00:00
-- url     : https://prove2.me/theorems/7e799627-fcae-5cf4-a44a-39b10471e12d
-- title:
--   Non Neg Lift
-- statement:
--   Definitions and structural lemmas for Non Neg Lift, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/NonNegLift.lean

import Definitions.hex_2d.hex_6c.Def_Quantum_QuantumEntropy_UmegakiDPI_Continuity
import Definitions.hex_7b.hex_5d.Def_Quantum_QuantumEntropy_UmegakiDPI_Provider
import Theorems.hex_40.hex_c3.Thm_HaarUnitaryCLM_traceOutLeft_toLinearMap
import Theorems.hex_c5.hex_8e.Thm_HaarUnitaryCLM_traceOutRight_toLinearMap
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
import Theorems.hex_b3.hex_c1.Thm_QuantumEntropy_trace_re_pos_of_ne_zero
import Theorems.hex_b6.hex_a8.Thm_SandwichedRenyiRelativeEntropy_faithfulApprox_one_pdSetLM
import Theorems.hex_44.hex_6b.Thm_SandwichedRenyiRelativeEntropy_faithfulApprox_pdSetLM
import Theorems.hex_d9.hex_1d.Thm_SandwichedRenyiRelativeEntropy_isUnit_of_pdSetLM
import Theorems.hex_87.hex_09.Thm_SandwichedRenyiRelativeEntropy_nonneg_add_pos_smul_one_pdSetLM
import Theorems.hex_6d.hex_38.Thm_SandwichedRenyiRelativeEntropy_nonneg_le_smul_of_suppLE
import Theorems.hex_67.hex_a3.Thm_SandwichedRenyiRelativeEntropy_nonneg_of_pdSetLM
import Theorems.hex_32.hex_22.Thm_SandwichedRenyiRelativeEntropy_pdSetLM_strictPositivity_certificate
import Theorems.hex_a0.hex_a8.Thm_SandwichedRenyiRelativeEntropy_supportLE_map_of_cptp
import Theorems.hex_4d.hex_15.Thm_SandwichedRenyiRelativeEntropy_tendsto_faithfulApprox
import Theorems.hex_2b.hex_40.Thm_SandwichedRenyiRelativeEntropy_umegakiNorm_eq_toContinuousLinearMap
import Theorems.hex_d2.hex_44.Thm_SandwichedRenyiRelativeEntropy_umegakiRelEntropyNN_of_not_supportLE
import Theorems.hex_d0.hex_4d.Thm_SandwichedRenyiRelativeEntropy_umegakiRelEntropyNN_of_supportLE
import Theorems.hex_eb.hex_48.Thm_UmegakiDPI_faithfulApprox_toFun_eq
import Theorems.hex_d0.hex_9b.Thm_UmegakiDPI_tendsto_umegakiNorm_faithful
import Theorems.hex_2c.hex_d1.Thm_UmegakiDPI_tendsto_umegakiNorm_perturb
import Theorems.hex_c1.hex_54.Thm_UmegakiDPI_tendsto_umegakiNorm_within
attribute [local simp] HaarUnitaryCLM.traceOutLeft_toLinearMap
attribute [local simp] HaarUnitaryCLM.traceOutRight_toLinearMap
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockOp_star
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero


set_option autoImplicit true
namespace UmegakiDPI
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory
open scoped ComplexOrder Topology
universe u
noncomputable abbrev faithfulApproximation
    {ℋ 𝒦 : Type u} [Qudit ℋ] [Nontrivial ℋ] [Qudit 𝒦] [Nontrivial 𝒦]
    (Φ : QuantumChannel.CPTP ℋ 𝒦) (lam : ℝ)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    QuantumChannel.CPTP ℋ 𝒦 :=
  SandwichedRenyiRelativeEntropy.faithfulApprox Φ lam hlam0 hlam1
alias faithfulApproximation_one_pdSetLM :=
  SandwichedRenyiRelativeEntropy.faithfulApprox_one_pdSetLM
alias faithfulApproximation_pdSetLM :=
  SandwichedRenyiRelativeEntropy.faithfulApprox_pdSetLM
alias faithfulApproximation_tendsto :=
  SandwichedRenyiRelativeEntropy.tendsto_faithfulApprox
alias faithfulApproximation_toFun_eq :=
  UmegakiDPI.faithfulApprox_toFun_eq
section Umegaki
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
lemma faithfulApproxNorm_le {𝒦 : Type u} [Qudit 𝒦] [Nontrivial 𝒦]
    (Φ : CPTP ℋ 𝒦)
    {ρ σ : L ℋ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hρ0 : ρ ≠ 0)
    (hsupp : SupportLE ρ σ)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    umegakiNorm
        ((faithfulApprox Φ lam hlam0.le hlam1).toFun ρ)
        ((faithfulApprox Φ lam hlam0.le hlam1).toFun σ) ≤
      umegakiNorm ρ σ := by
  have hσ0 : σ ≠ 0 := by
    rintro rfl
    obtain ⟨_, _, h⟩ := nonneg_le_smul_of_suppLE hρ hσ hsupp
    exact hρ0 (le_antisymm (by simpa using h) hρ)
  set F := faithfulApprox Φ lam hlam0.le hlam1 with hF
  have hFρ : F.toFun ρ ∈ pdSetLM (ℋ := 𝒦) :=
    faithfulApprox_pdSetLM Φ hlam0 hlam1 hρ hρ0
  have hFσ : F.toFun σ ∈ pdSetLM (ℋ := 𝒦) :=
    faithfulApprox_pdSetLM Φ hlam0 hlam1 hσ hσ0
  have hpd (τ : L ℋ) (hτ : 0 ≤ τ) (ε : ℝ) (hε : 0 < ε) :
      τ + (ε : ℂ) • 1 ∈ pdSetLM (ℋ := ℋ) :=
    nonneg_add_pos_smul_one_pdSetLM hτ hε
  have hFcont (τ : L ℋ) : Continuous (fun ε : ℝ =>
      F.toFun (τ + (ε : ℂ) • 1)) :=
    (LinearMap.continuous_of_finiteDimensional
      F.toLinearMap).comp (by fun_prop)
  have h_pert : ∀ ε : ℝ, 0 < ε →
      umegakiNorm
          (F.toFun (ρ + (ε : ℂ) • 1))
          (F.toFun (σ + (ε : ℂ) • 1))
        ≤ umegakiNorm (ρ + (ε : ℂ) • 1) (σ + (ε : ℂ) • 1) := by
    intro ε hε
    have hρε := hpd ρ hρ ε hε
    have hσε := hpd σ hσ ε hε
    exact UmegakiDPI.monotoneOnPosDef F hρε hσε
      (faithfulApprox_pdSetLM Φ hlam0 hlam1
        (nonneg_of_pdSetLM hρε) (isUnit_of_pdSetLM hρε).ne_zero)
      (faithfulApprox_pdSetLM Φ hlam0 hlam1
        (nonneg_of_pdSetLM hσε) (isUnit_of_pdSetLM hσε).ne_zero)
  have h_RHS := tendsto_umegakiNorm_perturb hρ hσ hρ0 hsupp
  have hpd2sa : ∀ {τ : L 𝒦},
      τ ∈ pdSetLM (ℋ := 𝒦) → IsSelfAdjoint τ ∧ IsUnit τ :=
    fun hτ => ⟨((pdSetLM_strictPositivity_certificate _).1 hτ).1.isSelfAdjoint,
      isUnit_of_pdSetLM hτ⟩
  have hFmem (τ : L ℋ) (hτ : 0 ≤ τ) : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      IsSelfAdjoint (F.toFun (τ + (ε : ℂ) • 1)) ∧
        IsUnit (F.toFun (τ + (ε : ℂ) • 1)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hτε := hpd τ hτ ε hε
    exact hpd2sa (faithfulApprox_pdSetLM Φ hlam0 hlam1
      (nonneg_of_pdSetLM hτε) (isUnit_of_pdSetLM hτε).ne_zero)
  have h_LHS : Filter.Tendsto
      (fun ε : ℝ => umegakiNorm
        (F.toFun (ρ + (ε : ℂ) • 1))
        (F.toFun (σ + (ε : ℂ) • 1)))
      (𝓝[>] (0:ℝ)) (𝓝 (umegakiNorm
        (F.toFun ρ)
        (F.toFun σ))) := by
    refine tendsto_umegakiNorm_within
      (a := fun ε => F.toFun (ρ + (ε : ℂ) • 1))
      (b := fun ε => F.toFun (σ + (ε : ℂ) • 1))
      (a₀ := F.toFun ρ) (b₀ := F.toFun σ)
      (by simpa using ((hFcont ρ).tendsto 0).mono_left nhdsWithin_le_nhds)
      (by simpa using ((hFcont σ).tendsto 0).mono_left nhdsWithin_le_nhds)
      (hFmem ρ hρ) (hFmem σ hσ) (hpd2sa hFρ) (hpd2sa hFσ)
      (ne_of_gt (QuantumEntropy.trace_re_pos_of_ne_zero
        (nonneg_of_pdSetLM hFρ) (isUnit_of_pdSetLM hFρ).ne_zero))
  haveI : (𝓝[>] (0:ℝ)).NeBot := nhdsWithin_Ioi_neBot (le_refl 0)
  exact le_of_tendsto_of_tendsto h_LHS h_RHS (Filter.eventually_of_mem self_mem_nhdsWithin h_pert)
set_option Elab.async false in
theorem monotoneNormOnNonNeg
    {𝒦 : Type u} [Qudit 𝒦] [Nontrivial 𝒦]
    (Φ : CPTP ℋ 𝒦)
    {ρ σ : L ℋ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (hsupp : SupportLE ρ σ) :
    umegakiNorm (Φ.toFun ρ)
      (Φ.toFun σ) ≤ umegakiNorm ρ σ := by
  by_cases hρ0 : ρ = 0
  · subst hρ0
    rw [show Φ.toFun 0 = 0 from by
      change Φ.toLinearMap 0 = 0
      exact map_zero Φ.toLinearMap]
    simp only [umegakiNorm_eq_toContinuousLinearMap, map_zero, Complex.zero_re, div_zero,
      le_refl]
  · have step1 : ∀ (l : {l : ℝ // 0 < l ∧ l ≤ 1}),
        umegakiNorm
          ((faithfulApprox Φ l.val l.property.1.le l.property.2).toFun ρ)
          ((faithfulApprox Φ l.val l.property.1.le l.property.2).toFun σ) ≤
            umegakiNorm ρ σ :=
      fun l => faithfulApproxNorm_le Φ hρ hσ hρ0 hsupp l.2.1 l.2.2
    haveI hNeBot : (Filter.comap (fun l : {l : ℝ // 0 < l ∧ l ≤ 1} => l.val)
        (𝓝[>] (0:ℝ))).NeBot := by
      refine Filter.comap_neBot fun t ht => ?_
      obtain ⟨U, hU_open, hU0, hU_sub⟩ := mem_nhdsWithin.mp ht
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (hU_open.mem_nhds hU0)
      have hx_pos : (0 : ℝ) < min (δ / 2) 1 := lt_min (by positivity) one_pos
      refine ⟨⟨min (δ / 2) 1, hx_pos, min_le_right _ _⟩, ?_⟩
      apply hU_sub
      refine ⟨hball ?_, hx_pos⟩
      simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    exact le_of_tendsto (tendsto_umegakiNorm_faithful Φ hρ hσ hρ0 hsupp)
      (Filter.Eventually.of_forall step1)
theorem monotoneOnNonNeg
    {𝒦 : Type u} [Qudit 𝒦] [Nontrivial 𝒦]
    (Φ : CPTP ℋ 𝒦)
    {ρ σ : L ℋ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) :
    umegakiRelEntropyNN (Φ.toFun ρ)
      (Φ.toFun σ) ≤ umegakiRelEntropyNN ρ σ := by
  by_cases hsupp : SupportLE ρ σ
  · -- support holds: both sides are real, reduce to the core DPI
    have hΦsupp := supportLE_map_of_cptp Φ hρ hσ hsupp
    rw [umegakiRelEntropyNN_of_supportLE hΦsupp,
      umegakiRelEntropyNN_of_supportLE hsupp,
      EReal.coe_le_coe_iff]
    exact monotoneNormOnNonNeg Φ hρ hσ hsupp
  · -- support fails: the right-hand side is `⊤`
    rw [umegakiRelEntropyNN_of_not_supportLE hsupp]
    exact le_top
end Umegaki
alias monotoneNormOnNonNeg._simp_1_1 :=
  UmegakiDPI.monotoneNormOnNonNeg._simp_1
alias monotoneNormOnNonNeg._simp_1_2 :=
  UmegakiDPI.monotoneNormOnNonNeg._simp_2
end UmegakiDPI
namespace SandwichedRenyiRelativeEntropy
@[deprecated UmegakiDPI.faithfulApproxNorm_le (since := "2026-09-03")]
alias umegakiNorm_faithfulApprox_le := UmegakiDPI.faithfulApproxNorm_le
@[deprecated UmegakiDPI.monotoneNormOnNonNeg (since := "2026-09-03")]
alias umegakiNorm_monotone_nn := UmegakiDPI.monotoneNormOnNonNeg
alias umegakiNorm_monotone_nn._simp_1_1 :=
  UmegakiDPI.monotoneNormOnNonNeg._simp_1_1
alias umegakiNorm_monotone_nn._simp_1_2 :=
  UmegakiDPI.monotoneNormOnNonNeg._simp_1_2
@[deprecated UmegakiDPI.monotoneOnNonNeg (since := "2026-09-03")]
alias umegakiRelEntropyNN_monotone := UmegakiDPI.monotoneOnNonNeg
end SandwichedRenyiRelativeEntropy


