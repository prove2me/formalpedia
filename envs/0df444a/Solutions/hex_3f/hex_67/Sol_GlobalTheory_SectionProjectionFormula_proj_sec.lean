-- Prove2me | solution 1 for GlobalTheory.SectionProjectionFormula.proj_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:55:00.867903+00:00
-- url     : https://prove2.me/submissions/d23b5fe5-c8f8-4378-83cd-abbac4a29a9f

import Mathlib
import Definitions.hex_5d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousSec
import Theorems.hex_6c.hex_c6.Thm_GlobalTheory_SectionProjectionFormula_proj_apply
import Theorems.hex_aa.hex_9f.Thm_GlobalTheory_SectionProjectionFormula_list_ite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Measure Topology
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.SectionProjectionFormula
variable {ι : Type} [Fintype ι] {A : Type} {B : ι → Type} {G : Type}
  [Group G] [Group A] [∀ i, Group (B i)]
namespace GlobalTheory.SectionProjectionFormula
theorem _root_.solution (πA : G →* A) (πB : (i : ι) → G →* B i) (jA : A → G) (jB : (i : ι) → B i → G)
    (h1 : ∀ (a : A), πA (jA a) = a) (h2 : ∀ (i : ι) (b : B i), πA (jB i b) = (1 : A))
    (h3 : ∀ (i : ι) (a : A), πB i (jA a) = (1 : B i))
    (h4 : ∀ (i : ι) (b : B i), πB i (jB i b) = b)
    (h5 : ∀ (i i' : ι) (b : B i'), i' ≠ i → πB i (jB i' b) = (1 : B i))
    (y : A × ((i : ι) → B i)) : proj πA πB (sec jA jB y) = y := by
  classical
  rw [proj_apply]
  unfold sec secB
  ext
  · simp only [map_mul, h1, MonoidHom.map_list_prod, List.map_map]
    rw [List.prod_eq_one, mul_one]
    intro z hz
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hz
    exact h2 i _
  · rename_i j
    simp only [map_mul, h3, MonoidHom.map_list_prod, List.map_map, one_mul]
    have : ((Finset.univ : Finset ι).toList.map ((πB j) ∘ fun i => jB i (y.2 i))) =
        (Finset.univ : Finset ι).toList.map (fun i => if i = j then y.2 j else 1) := by
      apply List.map_congr_left
      intro i _
      by_cases hij : i = j
      · subst hij; simp [h4]
      · simp [hij, h5 j i _ hij]
    rw [this, list_ite _ (Finset.nodup_toList _)]
    simp
end GlobalTheory.SectionProjectionFormula
