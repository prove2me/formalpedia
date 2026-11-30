-- Prove2me | Definitions.hex_1a.hex_6a.Def_RDR_HookContent_Core
-- name    : RDR_HookContent_Core
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T03:00:01.520627+00:00
-- url     : https://prove2.me/theorems/1a6a7232-a9da-5c8a-9962-3adee769f475
-- title:
--   Finite hook-content algorithm on a fixed square grid
-- statement:
--   Let $B$ be a nonnegative integer. A filling assigns an integer to each cell of a fixed $B\times B$ grid. The modified jeu-de-taquin procedure slides a distinguished entry right or down according to its two neighboring values, interpreting an absent neighbor as infinity. The forward hook-content algorithm processes present cells in descending column order and records the accompanying hook entries.
--
--   $$\operatorname{HC}(C)=(T,H).$$
--
--   The algorithm uses at most $2B$ local steps per processed cell. The grid mask, shifted filling, and region-order predicate are included so that its ordering and sampling properties can be proved independently of a circuit realization.
-- source:
--   Krattenthaler, Another involution principle-free bijective proof of Stanley’s hook-content formula, JCTA 88 (1999), arXiv:math/9807068, Definition JT and Algorithm HC, preprint pp. 4–5; supporting tableau sampler for Lowe–Tan, STOC 2027 submission #994, §5.2.

import Mathlib
set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq
abbrev HookGrid (n : ℕ) := Fin n×Fin n
def diagramHookGrid (n : ℕ) (lam : YoungDiagram) : HookGrid n → Bool :=
  fun c => decide ((c.1.val,c.2.val) ∈ lam.cells)
namespace HookContent
def cellCode {B : ℕ} (c : HookGrid B) : ℕ:=(finProdFinEquiv (c.2,c.1)).val
def codeCell {B : ℕ} (i : Fin (B*B)) : HookGrid B:=
  ((finProdFinEquiv.symm i).2,(finProdFinEquiv.symm i).1)
end HookContent
namespace HookContent
abbrev Filling (B : ℕ) := HookGrid B → ℤ
abbrev JTState (B : ℕ) := Filling B × HookGrid B
abbrev HCState (B : ℕ) := Filling B × Filling B
def rightCell {B : ℕ} (c : HookGrid B) : Option (HookGrid B) :=
  if h : c.2.val+1 < B then some (c.1,⟨c.2.val+1,h⟩) else none
def downCell {B : ℕ} (c : HookGrid B) : Option (HookGrid B) :=
  if h : c.1.val+1 < B then some (⟨c.1.val+1,h⟩,c.2) else none


def neighbor {B : ℕ} (grid : HookGrid B → Bool) (T : Filling B) : Option (HookGrid B) → WithTop ℤ
  | none=>⊤
  | some c=>bif grid c then (T c : WithTop ℤ) else ⊤


def jtStep {B : ℕ} (grid : HookGrid B → Bool) (state : JTState B) : JTState B :=
  let T:=state.1
  let c:=state.2
  let s:=T c
  let x:=neighbor grid T (rightCell c)
  let y:=neighbor grid T (downCell c)
  if (s : WithTop ℤ) ≤ x ∧ (s : WithTop ℤ) < y then state
  else if x+1 < y then
    match rightCell c with
    | none=>state
    | some d=>bif grid d then (Function.update (Function.update T c (T d+1)) d s,d) else state
  else
    match downCell c with
    | none=>state
    | some d=>bif grid d then (Function.update (Function.update T c (T d-1)) d s,d) else state


def jtRun {B : ℕ} (grid : HookGrid B → Bool) (T : Filling B) (start : HookGrid B) : JTState B :=
  (jtStep grid)^[2*B] (T,start)


def hookUpdate {B : ℕ} (H : Filling B) (start finish : HookGrid B) (c : HookGrid B) : ℤ :=
  if h : c.2=start.2 ∧ start.1.val ≤ c.1.val ∧ c.1.val < finish.1.val then
    H (⟨c.1.val+1,by have hf:=finish.1.isLt;omega⟩,c.2)+1
  else if c=(finish.1,start.2) then (start.2.val : ℤ)-(finish.2.val : ℤ) else H c


def processCell {B : ℕ} (grid : HookGrid B → Bool) (state : HCState B) (start : HookGrid B) : HCState B :=
  bif grid start then
    let out:=jtRun grid state.1 start
    (out.1,hookUpdate state.2 start out.2)
  else state


def gridOrder (B : ℕ) : List (HookGrid B) :=
  (List.finRange (B*B)).reverse.map codeCell
def algorithm {B : ℕ} (grid : HookGrid B → Bool) (C : Filling B) : HCState B :=
  (gridOrder B).foldl (processCell grid) (C,fun _=>0)


def IsContentTabloid {B : ℕ} (grid : HookGrid B → Bool) (b : ℕ) (C : Filling B) : Prop :=
  ∀ c : HookGrid B,grid c=true → 1+(c.1.val : ℤ)-(c.2.val : ℤ) ≤ C c ∧ C c ≤ (b : ℤ)
end HookContent
namespace HookContent
def cellContent {B : ℕ} (c : HookGrid B) : ℤ:=(c.2.val : ℤ)-(c.1.val : ℤ)
def shiftedFilling {B : ℕ} (T : Filling B) (c : HookGrid B) : ℤ:=T c+cellContent c
end HookContent
namespace HookContent
def processedRegion (B : ℕ) (nu : YoungDiagram) (k : ℕ) : Set (HookGrid B):=
  {c | (c.1.val,c.2.val)∈nu ∧ k ≤ cellCode c}
end HookContent
namespace HookContent
def RegionOrdered {B : ℕ} (P : Set (HookGrid B)) (A : Filling B) : Prop :=
  (∀ a b : HookGrid B,a∈P → b∈P → a.1=b.1 → a.2.val < b.2.val → A a < A b) ∧
  (∀ a b : HookGrid B,a∈P → b∈P → a.2=b.2 → a.1.val < b.1.val → A a ≤ A b)
end HookContent
end RandomDimReduction.Channel


