-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.integrable_add_unipMatrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:50:15.749138+00:00
-- url     : https://prove2.me/submissions/9f1e43ab-a3ae-4e56-ae07-156a4f6de2e5

import Mathlib
import Definitions.hex_35.hex_e9.Def_GroundTheory_AutomorphicForms_GL2_GJParabolicFubini
import Definitions.hex_54.hex_e0.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZeta
import Definitions.hex_9f.hex_93.Def_GroundTheory_AutomorphicForms_HaarCosets
import Definitions.hex_9f.hex_9f.Def_GroundTheory_AutomorphicForms_GL2_GJInducedZeta
import Theorems.hex_60.hex_cf.Thm_GroundTheory_Automorphic_GodementJacquet_mem_valBall_neg_iff
import Theorems.hex_45.hex_f5.Thm_GroundTheory_Automorphic_GodementJacquet_continuous_unipMatrix
import Theorems.hex_cf.hex_b5.Thm_GroundTheory_Automorphic_GodementJacquet_IsSchwartzBruhat_exists_invariant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Iwasawa Measures MeasureTheory Polynomial ValuativeRel Topology
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {α : Type*} [LinearOrder α] {β : Fin n → α} [MeasurableSpace F] [BorelSpace F]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (μ𝔫 : Measure (UnipotentIndex n β → F)) [μ𝔫.IsAddHaarMeasure]
    {Φ : Matrix (Fin n) (Fin n) F → ℂ} (hΦ : IsSchwartzBruhat Φ) {X : Matrix (Fin n) (Fin n) F}
    (hX : ∀ i j, β i ≠ β j → X i j = 0) :
    Integrable (fun u => Φ (X + unipMatrix F u)) μ𝔫 := by
  obtain ⟨r, A, -, hsupp⟩ := hΦ.exists_invariant
  refine Continuous.integrable_of_hasCompactSupport
    (hΦ.1.continuous.comp (continuous_const.add continuous_unipMatrix)) ?_
  refine HasCompactSupport.intro (K := Set.univ.pi fun _ => (LocalField.valBall F (-(A : ℤ)) : Set F))
    (isCompact_univ_pi fun _ => LocalField.isCompact_valBall _) fun u hu => ?_
  by_contra hne
  apply hu
  intro t _
  obtain ⟨⟨i, j⟩, h⟩ := t
  have h1 := hsupp _ hne i j
  rw [Matrix.add_apply, hX i j (ne_of_lt h), zero_add, unipMatrix_apply_of_lt _ h] at h1
  exact mem_valBall_neg_iff.2 h1
end GroundTheory.Automorphic.GodementJacquet
