-- Prove2me | solution 1 for Antitone.tendsto_rightLimWithin_within
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:55:41.07166+00:00
-- url     : https://prove2.me/submissions/e9dc0188-b644-4f67-bb39-471646b637d7

import Definitions.hex_05.hex_a5.Def_BrownianMotion_Auxiliary_LeftLimWithin_F000_BM8fd8dc52
import Theorems.hex_e6.hex_1a.Thm_Monotone_tendsto_rightLimWithin_within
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
variable [TopologicalSpace α] [OrderTopology α]
theorem solution (x : α) :
    Tendsto f (𝓝[Ioi x ∩ s] x) (𝓝[≤] rightLimWithin f s x) :=
  hf.dual_right.tendsto_rightLimWithin_within x
