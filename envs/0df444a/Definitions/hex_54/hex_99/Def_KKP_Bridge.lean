-- Prove2me | Definitions.hex_54.hex_99.Def_KKP_Bridge
-- name    : KKP_Bridge
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T02:48:10.613579+00:00
-- url     : https://prove2.me/theorems/54995c0b-346b-508c-9684-341ee7e8c0c4
-- title:
--   Bridge
-- statement:
--   Definitions and structural lemmas for Bridge, from Idris Ali Shaik; reuses five Apache-2.0 BN spectral modules by Shengtong Zhang (shaikidris/kkp-connected-spectral-counterexamples; see pinned LICENSE and formalization.yaml)'s pinned Connected counterexamples to the exact color-critical two-eigenvalue spectral bound development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/KKP/Bridge.lean

module
public import Mathlib
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace KKP
abbrev BridgeVertex (s : ℕ) := (Fin 3 × Fin s) ⊕ Fin 4
instance bridgeVertexNontrivial (s : ℕ) : Nontrivial (BridgeVertex s) := by
  refine ⟨⟨Sum.inr 0, Sum.inr 1, ?_⟩⟩
  intro h
  have h01 : (0 : Fin 4) = 1 := Sum.inr.inj h
  exact (by decide : (0 : Fin 4) ≠ 1) h01
def bridgeAdj (s : ℕ) : BridgeVertex s → BridgeVertex s → Prop
  | .inl (i, _), .inl (j, _) => i ≠ j
  | .inr a, .inr b => a ≠ b
  | .inl (i, a), .inr b => i.val = 0 ∧ a.val = 0 ∧ b.val = 0
  | .inr b, .inl (i, a) => i.val = 0 ∧ a.val = 0 ∧ b.val = 0
def bridgeGraph (s : ℕ) : SimpleGraph (BridgeVertex s) where
  Adj := bridgeAdj s
  symm := ⟨fun v w => match v, w with
    | .inl (_, _), .inl (_, _) => fun h => Ne.symm h
    | .inr _, .inr _ => fun h => Ne.symm h
    | .inl (_, _), .inr _ => fun h => h
    | .inr _, .inl (_, _) => fun h => h⟩
  loopless := ⟨fun v => match v with
    | .inl (_, _) => fun h => h rfl
    | .inr _ => fun h => h rfl⟩
instance bridgeAdjDecidable (s : ℕ) : DecidableRel (bridgeGraph s).Adj :=
  fun v w => match v, w with
    | .inl (i, _), .inl (j, _) => inferInstanceAs (Decidable (i ≠ j))
    | .inr a, .inr b => inferInstanceAs (Decidable (a ≠ b))
    | .inl (i, a), .inr b =>
      inferInstanceAs (Decidable (i.val = 0 ∧ a.val = 0 ∧ b.val = 0))
    | .inr b, .inl (i, a) =>
      inferInstanceAs (Decidable (i.val = 0 ∧ a.val = 0 ∧ b.val = 0))
def forbiddenGraph : SimpleGraph (Fin 5) where
  Adj i j := i ≠ j ∧ ¬ (3 ≤ i.val ∧ 3 ≤ j.val)
  symm := ⟨fun i j h => ⟨Ne.symm h.1, fun hji => h.2 ⟨hji.2, hji.1⟩⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩
instance forbiddenAdjDecidable : DecidableRel forbiddenGraph.Adj :=
  fun i j => inferInstanceAs (Decidable (i ≠ j ∧ ¬ (3 ≤ i.val ∧ 3 ≤ j.val)))
def witnessU (s : ℕ) : BridgeVertex s → ℝ
  | .inl _ => 1
  | .inr _ => 0
def witnessV (s : ℕ) : BridgeVertex s → ℝ
  | .inl (i, a) => if i.val = 0 then (if a.val = 0 then (s : ℝ) - 1 else -1) else 0
  | .inr _ => 3 * (s : ℝ)
open Matrix
def forbiddenColoring : forbiddenGraph.Coloring (Fin 4) :=
  .mk (fun i => ⟨min i.val 3, by omega⟩) (by decide +kernel)
def forbiddenDeletedColoring :
    (forbiddenGraph.deleteEdges {s(0, 1)}).Coloring (Fin 3) :=
  .mk (fun i => ⟨if i.val ≤ 1 then 0 else if i.val = 2 then 1 else 2, by
    split_ifs <;> omega⟩) (by decide +kernel)
end KKP


