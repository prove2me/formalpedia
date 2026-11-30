-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise123.greedyElement_isTotal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:24:08.472038+00:00
-- url     : https://prove2.me/submissions/d720038d-85da-442b-ad2e-efb24a73ec4e

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_8d.hex_59.Def_Scott1980_Neighborhood_Exercise123
import Theorems.hex_61.hex_ae.Thm_Scott1980_Neighborhood_Exercise123_greedyElement_mem_Y
import Theorems.hex_2f.hex_64.Thm_Scott1980_Neighborhood_Exercise123_greedyElement_mem_acc

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise123
open NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α) (enum : ℕ → Set α) [DecidablePred V.mem]
variable (henum : ∀ n, V.mem (enum n))
include henum
variable (hsurj : ∀ {X : Set α}, V.mem X → ∃ n, enum n = X)
include hsurj
namespace Scott1980.Neighborhood.Exercise123
theorem _root_.solution : V.IsTotal (greedyElement V enum henum) := by
  intro z hz W hW
  obtain ⟨k, rfl⟩ := hsurj (z.sub hW)
  cases k with
  | zero =>
    have : Y V enum 0 = enum 0 := Y_zero V enum
    rw [← this]
    exact greedyElement_mem_Y V enum henum 0
  | succ m =>
    by_cases h : cond V enum m
    · have hYk : Y V enum (m + 1) = enum (m + 1) := Y_succ_pos V enum h
      rw [← hYk]
      exact greedyElement_mem_Y V enum henum (m + 1)
    · exfalso
      apply h
      have hacc_z : z.mem (acc V enum m) := hz _ (greedyElement_mem_acc V enum henum m)
      have : z.mem (acc V enum m ∩ enum (m + 1)) := z.inter_mem hacc_z hW
      exact z.sub this
end Scott1980.Neighborhood.Exercise123
