-- Prove2me | solution 2 for Phillips.chi_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:51:48.798641+00:00
-- url     : https://prove2.me/submissions/8624a154-e464-4e52-9a24-230e8918bc52

module
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Instances.Nat
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Definitions.hex_3c.hex_0e.Def_ALCS_Background_Phillips
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Filter
open scoped BigOperators Topology
set_option maxHeartbeats 800000
open Phillips
attribute [local instance] Classical.propDecidable
variable {𝕜 : Type*} [RCLike 𝕜]
theorem solution (S : Set ℕ) (k : ℕ) :
    chi (𝕜 := 𝕜) S k = if k ∈ S then 1 else 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
