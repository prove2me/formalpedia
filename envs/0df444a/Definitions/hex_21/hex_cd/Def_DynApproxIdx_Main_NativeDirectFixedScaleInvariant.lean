-- Prove2me | Definitions.hex_21.hex_cd.Def_DynApproxIdx_Main_NativeDirectFixedScaleInvariant
-- name    : DynApproxIdx_Main_NativeDirectFixedScaleInvariant
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T01:49:28.536565+00:00
-- url     : https://prove2.me/theorems/21cd0281-b67f-5129-8a38-a2c7a94aaa0a
-- title:
--   Discharge direct-query invariants and count charges
-- statement:
--   A completed direct query preserves the persistent image and its coin cursor. Its returned range pays the direct reporting cost within the fixed-scale charge.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_a2.hex_21.Def_DynApproxIdx_Main_NativeAssembleCoinFixedScale

namespace DynApproxIdx.Main.NativeDirectFixedScaleInvariant
open DynBrooks
open FixedScaleDispatch (Header charge overhead)
open FixedScaleController (header)
open NativeAssembleCoinFixedScale (Handoff Handlers)

def isEdit : Op → Bool
  | .qry .. => false
  | _ => true

def editHistory (σ : List Op) (i : ℕ) := (σ.take i).filter isEdit

abbrev Image (w : ℕ) := List Op → List ℕ → ℕ → (ℕ→BitVec w) → Prop

def Stable {w : ℕ} (image : Image w) := ∀ es ts coins a b,image es ts coins a →
  (∀j,128 ≤ j → j≠header+2 → b j=a j) → image es ts coins b

def Invariant {w : ℕ} (image : Image w) (σ : List Op) (k entry i : ℕ) (u : Config w) :=
  u.pc=entry ∧ u.input=[] ∧ Header u k (textAt σ i).length i ∧
  image (editHistory σ i) (textAt σ i) u.coinPos u.mem

def Spec : Prop :=
  ∀ (w : ℕ) (image : Image w) (σ : List Op) (k entry upd hard i : ℕ) (κ : QKind) (pat : List ℕ)
    (count : ℕ) (space F C : ℝ) (v u : Config w), Stable image →
    σ[i]?=some (.qry κ pat) → directCount k (textAt σ i).length pat.length κ=some count →
    Invariant image σ k entry i v →
    Handoff entry upd hard k i (.qry κ pat) (textAt σ i) space v u →
    4 ≤ C → (overhead+4 : ℝ) ≤ C*F →
    Invariant image σ k entry (i+1) u ∧
    (overhead+4*charge k (textAt σ i).length (.qry κ pat) : ℝ) ≤ C*(F+queryCharge k σ i)
end DynApproxIdx.Main.NativeDirectFixedScaleInvariant


