-- Prove2me | solution 1 for SumsDifferences.NonShannon.HS_joint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:09:22.744942+00:00
-- url     : https://prove2.me/submissions/149c17fc-d495-47e7-9db4-2e42ca50b44b

module
public import Mathlib
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
public import Definitions.hex_40.hex_f5.Def_SumDifference_CompanionInequality
public import Theorems.hex_1c.hex_07.Thm_SumsDifferences_pushEntropy_eq_of_comp


set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
open SumsDifferences.NonShannon
universe u v
variable {ι G : Type*} [DecidableEq G] [Zero G]
namespace SumsDifferences.NonShannon
theorem _root_.solution {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) (v : Fin 5 → ι → G)
    {S T : Finset (Fin 5)} {j₀ : Fin 5} (hj₀ : j₀ ∈ S) (hT : S.image jidx ∪ {4} = T) :
    HS s p (jointFam v) S = HS s p v T := by
  classical
  have h4 : ∀ j, jidx j ≠ 4 := by decide
  have h4T : (4 : Fin 5) ∈ T := hT ▸ Finset.mem_union_right _ (Finset.mem_singleton_self _)
  unfold HS
  refine pushEntropy_eq_of_comp hp
    (fun y t => if t = 4 then (y j₀).2 else if h : ∃ j ∈ S, jidx j = t then (y h.choose).1 else 0)
    (fun x j => if j ∈ S then (x (jidx j), x 4) else 0) ?_ ?_
  · intro i _
    funext t
    by_cases ht : t = 4
    · subst ht; simp [hj₀, h4T, jointFam]
    · by_cases hex : ∃ j ∈ S, jidx j = t
      · have hc := hex.choose_spec
        have htT : t ∈ T := hT ▸ Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, hc.1, hc.2⟩)
        simp only [ht, if_false, dif_pos hex, hc.1, if_true, htT, jointFam]
        rw [hc.2]
      · have htT : t ∉ T := by
          rw [← hT]
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton, not_or]
          exact ⟨hex, ht⟩
        simp [ht, hex, htT]
  · intro i _
    funext j
    by_cases hj : j ∈ S
    · have hjT : jidx j ∈ T := hT ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hj)
      simp [hj, hjT, h4T, jointFam]
    · simp [hj]
end SumsDifferences.NonShannon
