-- Prove2me | solution 1 for Antitone.rightLimWithin_le_leftLimWithin
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:55:41.007312+00:00
-- url     : https://prove2.me/submissions/d49bb5d8-6093-48ec-b84a-5d9b47b08ab6

import Definitions.hex_05.hex_a5.Def_BrownianMotion_Auxiliary_LeftLimWithin_F000_BM8fd8dc52
import Theorems.hex_ab.hex_bd.Thm_Antitone_rightLimWithin
import Theorems.hex_c5.hex_9d.Thm_Monotone_leftLimWithin_le_rightLimWithin
open Set Filter
open Topology
section
variable {α β : Type*} [LinearOrder α] [TopologicalSpace β]
open Function
end
open Function
namespace Monotone
variable {α β : Type*} [LinearOrder α] [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
  [OrderTopology β] {f : α → β} (hf : Monotone f) {s : Set α} {x y : α}
include hf
variable [TopologicalSpace α] [OrderTopology α]
end Monotone
open Antitone
variable {α β : Type*} [LinearOrder α] [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
  [OrderTopology β] {f : α → β} (hf : Antitone f) {s : Set α} {x y : α}
include hf
theorem solution (h : x ≤ y) :
    rightLimWithin f s y ≤ leftLimWithin f s x :=
  hf.dual_right.leftLimWithin_le_rightLimWithin h
