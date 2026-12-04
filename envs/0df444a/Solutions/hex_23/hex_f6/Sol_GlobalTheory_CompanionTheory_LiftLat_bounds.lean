-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LiftLat.bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T17:36:59.798613+00:00
-- url     : https://prove2.me/submissions/08762265-a7e4-48df-91ad-746e31055dcc

import Mathlib
import Definitions.hex_37.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BasisB
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_7b.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlmostFiniteModuleBoundedTorsionStatement
import Definitions.hex_25.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InverseLimitCohomologyComparisonStatement
import Definitions.hex_82.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SheafFiltrationProperty
import Definitions.hex_9d.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftPOfBounds
import Theorems.hex_dd.hex_b7.Thm_GlobalTheory_CompanionTheory_LiftLat_dividedPowerFiltration_one_eq
import Theorems.hex_5d.hex_c6.Thm_P2M_GlobalTheory_CompanionTheory_LiftLat_pow_le_pdP__33a55c41604e
import Theorems.hex_f4.hex_67.Thm_CrystallineSemistableComparison_Auxff_closed
import Theorems.hex_e8.hex_9f.Thm_GlobalTheory_T_almost_finite_module_bounded_torsion


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LiftLat
variable {R : Type} [CommRing R]
namespace GlobalTheory.CompanionTheory.LiftLat
theorem _root_.solution {I : Ideal R} {γ : DividedPowers I} {l m : ℕ} (h : LatBase γ l m) {M M' : Type 1} [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] (hM : AFG (l : R) M) (hM' : AFG (l : R) M') :
    ∃ k : ℕ, (∀ (x : M') (n : ℕ), (l : R) ^ n • x = 0 → (l : R) ^ k • x = 0) ∧
      (∀ x : M, (∀ n : ℕ, ∃ y, x = (l : R) ^ n • y) → (l : R) ^ k • x = 0) ∧
      ∀ x : ℕ → M, (∀ n, ∃ y, x (n + 1) - x n = (l : R) ^ n • y) → ∃ z : M, ∀ n, ∃ y, z - (l : R) ^ k • x n = (l : R) ^ n • y := by
  have hfg : I.FG := by
    have := h.fg 1
    rwa [dividedPowerFiltration_one_eq] at this
  have hnil : IsNilpotent I := ⟨m, by
    have := pow_le_pdP' γ m
    rw [h.tf.nil] at this
    exact le_bot_iff.1 this⟩
  have hcl : ∀ x : R, (∀ n : ℕ, x ∈ Ideal.span {(l : R) ^ n} ⊔ I) → x ∈ I := by
    have := h.closed 1
    rwa [dividedPowerFiltration_one_eq] at this
  have key := fun (N : Type 1) [AddCommGroup N] [Module R N] => GlobalTheory.T.almost_finite_module_bounded_torsion R I (l : R) hfg hnil h.prime h.val h.dv
    h.cpl.toIsPrecomplete hcl N
  obtain ⟨k₁, a₁, -, -⟩ := key M' hM'
  obtain ⟨k₂, -, b₂, c₂⟩ := key M hM
  refine ⟨k₁ + k₂, fun x n hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [pow_add, mul_comm, mul_smul, a₁ x n hx, smul_zero]
  · rw [pow_add, mul_smul, b₂ x hx, smul_zero]
  · obtain ⟨z, hz⟩ := c₂ x hx
    refine ⟨(l : R) ^ k₁ • z, fun n => ?_⟩
    obtain ⟨y, hy⟩ := hz n
    refine ⟨(l : R) ^ k₁ • y, ?_⟩
    rw [pow_add, mul_smul, ← smul_sub, hy, smul_comm]
end GlobalTheory.CompanionTheory.LiftLat
