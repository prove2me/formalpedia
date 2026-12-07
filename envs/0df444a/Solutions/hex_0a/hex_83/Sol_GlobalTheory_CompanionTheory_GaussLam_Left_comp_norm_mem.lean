-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GaussLam.Left.comp_norm_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:30:18.147827+00:00
-- url     : https://prove2.me/submissions/aab416a5-6dae-4239-b378-077be965b2e9

import Mathlib
import Definitions.hex_59.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GTil
import Definitions.hex_a4.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilGaussConstantSquare
import Theorems.hex_71.hex_ae.Thm_GroundTheory_LocalField_continuous_algebraNorm
import Theorems.hex_8b.hex_66.Thm_GroundTheory_LocalField_exists_invariant_of_mem_schwartzBruhat
import Theorems.hex_d5.hex_b2.Thm_GroundTheory_LocalField_ord_norm
import Theorems.hex_2d.hex_b8.Thm_GroundTheory_LocalField_residueDegree_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GaussLam GlobalTheory.CompanionTheory.GaussLam.Left
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [Fact (Module.finrank F E = 2)]
namespace GlobalTheory.CompanionTheory.GaussLam.Left
theorem _root_.solution {f : F → ℂ} (hf : f ∈ schwartzBruhat F) :
    (fun x : E => f (Algebra.norm F x)) ∈ schwartzBruhat E := by
  obtain ⟨N, M, -, hM⟩ := exists_invariant_of_mem_schwartzBruhat hf
  refine ⟨hf.1.comp_continuous (continuous_algebraNorm F E), ?_⟩
  refine HasCompactSupport.intro (isCompact_valBall (min M 0)) fun x hx => ?_
  by_contra h0
  apply hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx (zero_mem _)
  have hN0 : Algebra.norm F x ≠ 0 := Algebra.norm_ne_zero_iff.2 hx0
  have h1 := (mem_valBall_iff_le_ord hN0).1 (hM _ h0)
  rw [ord_norm (K := F) (L := E)] at h1
  have hd : (1 : ℤ) ≤ residueDegree F E := by exact_mod_cast residueDegree_pos F E
  show x ∈ valBall E (min M 0)
  rw [mem_valBall_iff_le_ord hx0]
  by_contra hlt
  push_neg at hlt
  have h2 : ord x < 0 := lt_of_lt_of_le hlt (min_le_right _ _)
  have h3 : ord x < M := lt_of_lt_of_le hlt (min_le_left _ _)
  nlinarith
end GlobalTheory.CompanionTheory.GaussLam.Left
