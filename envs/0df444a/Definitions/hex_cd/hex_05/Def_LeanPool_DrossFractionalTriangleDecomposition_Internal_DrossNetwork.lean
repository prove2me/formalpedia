-- Prove2me | Definitions.hex_cd.hex_05.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_DrossNetwork
-- name    : LeanPool_DrossFractionalTriangleDecomposition_Internal_DrossNetwork
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T20:23:15.680425+00:00
-- url     : https://prove2.me/theorems/cd056156-3f6e-5ede-b55e-dfbcbaeac381
-- title:
--   Dross Network
-- statement:
--   Definitions and structural lemmas for Dross Network, from Juan Pablo Traverso Gianini (jtraverso/dross-fractional-triangle-decomposition; see pinned Apache-2.0 LICENSE and source headers)'s pinned Dross theorem on fractional triangle decompositions for minimum degree at least 9n/10 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/DrossNetwork.lean

module
public import Definitions.hex_4d.hex_0a.Def_LeanPool_DrossFractionalTriangleDecomposition_Basic
public import Definitions.hex_b3.hex_fa.Def_LeanPool_MaxFlowMinCut
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Theorems.hex_39.hex_4d.Thm_Contrib_MaxFlowMinCut_mem_reachableSet
attribute [local simp] Contrib.MaxFlowMinCut.mem_reachableSet


set_option autoImplicit true
@[expose] public section
namespace LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V]
@[expose] public def triThrough (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (e : Sym2 V) : ℕ :=
  ((G.cliqueFinset 3).filter (fun t => e ∈ triEdges t)).card
public inductive Ghat (V : Type*) where
  | src : Ghat V
  | snk : Ghat V
  | edge : Sym2 V → Ghat V
  deriving DecidableEq
public instance [Fintype V] : Fintype (Ghat V) where
  elems := {Ghat.src, Ghat.snk} ∪ (Finset.univ.image Ghat.edge)
  complete := by rintro (_ | _ | e) <;> simp
@[expose] public def K4pair (G : SimpleGraph V) (e₁ e₂ : Sym2 V) : Prop :=
  ∃ a b c d : V, e₁ = s(a, b) ∧ e₂ = s(c, d) ∧
    ({a, b, c, d} : Finset V).card = 4 ∧ G.IsNClique 4 {a, b, c, d}
variable [Fintype V]
public instance (G : SimpleGraph V) [DecidableRel G.Adj] (e₁ e₂ : Sym2 V) :
    Decidable (K4pair G e₁ e₂) := by
  unfold K4pair
  infer_instance
@[expose] public noncomputable def cc (G : SimpleGraph V) [DecidableRel G.Adj]
    (wΔ : ℝ) : ℝ :=
  2 * wΔ / (3 * (G.minDegree : ℝ) - 3)
@[expose] public noncomputable def dcap (G : SimpleGraph V) [DecidableRel G.Adj]
    (wΔ : ℝ) : Ghat V → Ghat V → ℝ
  | Ghat.src, Ghat.edge e => max ((triThrough G e : ℝ) * wΔ - 1) 0
  | Ghat.edge e, Ghat.snk => max (1 - (triThrough G e : ℝ) * wΔ) 0
  | Ghat.edge e₁, Ghat.edge e₂ => if K4pair G e₁ e₂ then max (cc G wΔ) 0 else 0
  | _, _ => 0
@[expose] public noncomputable def drossNet (G : SimpleGraph V) [DecidableRel G.Adj]
    (wΔ : ℝ) : Contrib.MaxFlowMinCut.Network (Ghat V) where
  cap := dcap G wΔ
  capNonneg u v := by
    cases u <;> cases v <;> simp only [dcap] <;> positivity
  s := Ghat.src
  t := Ghat.snk
  st := by simp
@[expose] public noncomputable def demand (G : SimpleGraph V) [DecidableRel G.Adj]
    (wΔ : ℝ) : ℝ :=
  ∑ e ∈ G.edgeFinset, max ((triThrough G e : ℝ) * wΔ - 1) 0
end LeanPool.DrossFractionalTriangleDecomposition


