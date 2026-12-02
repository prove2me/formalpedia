-- Prove2me | solution 1 for GreedNorm.glb_load_monotone_subadditive
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:03:52.292745+00:00
-- url     : https://prove2.me/submissions/9a65ab76-993e-47e6-8741-37a76835887c

import Definitions.hex_ab.hex_48.Def_SymNormLoad_IsMonotoneSymmetricNorm
import Definitions.hex_c4.hex_62.Def_SubmodOrder_Subadditive
import Definitions.hex_cf.hex_f1.Def_GreedNorm_vecOn
import Definitions.hex_c8.hex_1d.Def_SubsamplingSM_Offline_IsMonotoneSetFn
import Definitions.hex_1e.hex_b7.Def_GreedNorm_glbLoad
import Definitions.hex_64.hex_ef.Def_GreedNorm_partialLoadVec
set_option autoImplicit false
open GreedNorm

theorem solution {n : ℕ} (v : Fin n → ℝ) (hv : ∀ j, 0 ≤ v j)
    (f : (Fin n → ℝ) → ℝ) (hf : SymNormLoad.IsMonotoneSymmetricNorm f) :
    (∀ S : Finset (Fin n), 0 ≤ f (vecOn v S)) ∧
      SubsamplingSM.Offline.IsMonotoneSetFn (fun S : Finset (Fin n) => f (vecOn v S)) ∧
      SubmodOrder.Subadditive (fun S : Finset (Fin n) => f (vecOn v S)) ∧
      ∀ (m : ℕ) (p : Fin m → Fin n → ℝ) (F : Fin m → (Fin n → ℝ) → ℝ) (σ : Fin n → Fin m),
        glbLoad p F σ =
          partialLoadVec (fun i S => F i (vecOn (p i) S)) (fun j => some (σ j)) := by
  have hnn : ∀ S : Finset (Fin n), 0 ≤ vecOn v S := by
    intro S j
    simp only [vecOn]
    split_ifs
    · exact hv j
    · exact le_refl 0
  refine ⟨fun S => hf.nonneg _, ?_, ?_, ?_⟩
  · intro A B hAB
    apply hf.mono _ _ (hnn A)
    intro j
    by_cases hjA : j ∈ A
    · have hjB := hAB hjA
      simp [vecOn, hjA, hjB]
    · simp only [vecOn, if_neg hjA]
      split_ifs
      · exact hv j
      · exact le_refl 0
  · intro A B
    calc
      f (vecOn v (A ∪ B)) ≤ f (vecOn v A + vecOn v B) := by
        apply hf.mono _ _ (hnn (A ∪ B))
        intro j
        simp only [vecOn, Pi.add_apply, Finset.mem_union]
        by_cases hA : j ∈ A <;> by_cases hB : j ∈ B <;> simp [hA, hB, hv j]
      _ ≤ f (vecOn v A) + f (vecOn v B) := hf.triangle _ _
  · intro m p F σ
    funext i
    apply congrArg (F i)
    funext j
    simp [glbLoad, glbVec, partialLoadVec, vecOn]
