-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.IsSchwartzBruhat.exists_eq_zero_of_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:34:13.270001+00:00
-- url     : https://prove2.me/submissions/ff300d63-956a-46e3-8665-4a281e4938b9

import Mathlib
import Definitions.hex_9d.hex_42.Def_GroundTheory_AutomorphicForms_GL2_IsAddHaarMeasureMatrixMeasureFinSq
import Definitions.hex_9d.hex_43.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockConv
import Theorems.hex_30.hex_fc.Thm_GroundTheory_Automorphic_GodementJacquet_coe_centralUnif_zpow
import Theorems.hex_cf.hex_b5.Thm_GroundTheory_Automorphic_GodementJacquet_IsSchwartzBruhat_exists_invariant
import Theorems.hex_60.hex_cf.Thm_GroundTheory_Automorphic_GodementJacquet_mem_valBall_neg_iff
import Theorems.hex_3c.hex_4b.Thm_GroundTheory_Automorphic_Parabolic_uniformizer_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open GLnLocal MeasureTheory Measure Polynomial ValuativeRel
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ}
variable [MeasurableSpace (GL (Fin m) F)] [BorelSpace (GL (Fin m) F)] [NeZero m] {α : ℂ}
  {c : GL (Fin m) F → ℂ}
namespace GroundTheory.Automorphic.GodementJacquet
namespace IsSchwartzBruhat
theorem _root_.solution {Φ : Matrix (Fin m) (Fin m) F → ℂ}
    (hΦ : IsSchwartzBruhat Φ) (B : ℕ) :
    ∃ J : ℤ, ∀ j ≥ J, ∀ g : GL (Fin m) F,
      (∀ i l, (g : Matrix (Fin m) (Fin m) F) i l ∈ LocalField.valBall F (-(B : ℤ))) →
      Φ ((centralUnif F m ^ j * g : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) = Φ 0 := by
  obtain ⟨r, A, hinv, -⟩ := hΦ.exists_invariant
  refine ⟨(r : ℤ) + B, fun j hj g hg => ?_⟩
  have hϖ : (GLnLocal.uniformizer F : F) ≠ 0 := Cartan.uniformizer_ne_zero F
  have hϖO : (GLnLocal.uniformizer F : F) ∈ 𝒪[F] := (GLnLocal.uniformizer F).2
  set t : ℕ := (j - r - B).toNat with ht
  have hjt : j = (r : ℤ) + B + t := by omega
  have h := hinv 0 ((centralUnif F m ^ j * g : GL (Fin m) F) : Matrix (Fin m) (Fin m) F)
    (fun i l => ?_)
  · rwa [zero_add] at h
  · refine ⟨(GLnLocal.uniformizer F : F) ^ t * ((GLnLocal.uniformizer F : F) ^ B * (g : Matrix (Fin m) (Fin m) F) i l),
      mul_mem (pow_mem hϖO t) (mem_valBall_neg_iff.1 (hg i l)), ?_⟩
    rw [Units.val_mul, coe_centralUnif_zpow, Matrix.smul_mul, one_mul, Matrix.smul_apply,
      smul_eq_mul, hjt, zpow_add₀ hϖ, zpow_add₀ hϖ, zpow_natCast, zpow_natCast, zpow_natCast]
    ring
end IsSchwartzBruhat
end GroundTheory.Automorphic.GodementJacquet
