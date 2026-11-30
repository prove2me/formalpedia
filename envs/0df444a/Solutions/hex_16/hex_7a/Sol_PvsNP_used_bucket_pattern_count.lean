-- Prove2me | solution 1 for PvsNP.used_bucket_pattern_count
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T01:34:08.977611+00:00
-- url     : https://prove2.me/submissions/8d01a7e8-fba7-4812-84c3-bbf56befdba4

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

theorem solution {Index Bucket : Type}
    [Fintype Index] [DecidableEq Bucket] [DecidableEq Index]
    (bucket : Index → Bucket) :
    let used := (Finset.univ : Finset Index).image bucket
    let lift := fun colors : used → Bool => fun i : Index =>
      colors ⟨bucket i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    ((Finset.univ : Finset (used → Bool)).image lift).card = 2 ^ used.card := by
  dsimp
  let used := (Finset.univ : Finset Index).image bucket
  let lift (colors : used → Bool) (i : Index) :=
    colors ⟨bucket i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  change ((Finset.univ : Finset (used → Bool)).image lift).card = 2 ^ used.card
  have injective : Function.Injective lift := by
    intro a b equal
    funext tag
    obtain ⟨i, _, hit⟩ := Finset.mem_image.mp tag.prop
    have same : (⟨bucket i, Finset.mem_image_of_mem bucket (Finset.mem_univ i)⟩ : used) = tag :=
      Subtype.ext hit
    have pointwise := congrFun equal i
    change a _ = b _ at pointwise
    simpa only [same] using pointwise
  rw [Finset.card_image_of_injective _ injective, Finset.card_univ, Fintype.card_fun]
  simp
