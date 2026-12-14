-- Prove2me | Definitions.hex_9c.hex_f9.Def_DSubmissionMultiscalePlanTrees2
-- name    : DSubmissionMultiscalePlanTrees2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:52:27.185517+00:00
-- url     : https://prove2.me/theorems/9cf9e56c-22ba-50ee-a0ed-924af9b5c688
-- title:
--   D module Submission.Multiscale.PlanTrees
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_b8.hex_e0.Def_DSubmissionMultiscaleSignature3
import Definitions.hex_37.hex_5a.Def_DSubmissionMultiscaleAuxIndex2
import Definitions.hex_a7.hex_16.Def_DSubmissionMultiscaleTreeBundleRAM
import Definitions.hex_f8.hex_d2.Def_DSubmissionEngineClassSetup
import Definitions.hex_1a.hex_f6.Def_DSubmissionEngineMoves
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility

set_option autoImplicit false

/-! # The prefix trees of the multiscale plan

Mathematical definitions of the ingress and egress tree tables. The planner RAM
computes exactly these lists.

* A label has a mixed-radix code: position `p` occupies bits `[off p, off p + r p)`.
* A block state of block `i` is `(s, k, φ)`: local difference size `s`, form index
  `k < |forms i s|` and flip index `φ < |flips i s|`. Its colouring of a position `p`
  of block `i` is `dot (form p) y + flip p`. Zero is red.
* Ingress level `i+1` expands every level-`i` node `(v, cs)` by the states `c` of
  block `i` that are source-eligible for `v`: exactly `s + target n s` red positions.
  Its flags are the out-slot axes `(p, y)` of block `i` whose symbol `(p, v p + y)` is
  blue, in both halves.
* Egress level `i+1` uses the destination-eligible states (exactly `target n s` red
  positions) and the red out-slot axes. -/

namespace Multiscale.Shape
open OAI.PowerSaving OAI.PowerSaving.Binary Finset
noncomputable section

variable (S : Shape) (B : S.Banks)

/-! ## Label codes -/

def off (p : Fin S.L) : ℕ := ∑ q ∈ univ.filter (fun q : Fin S.L => q < p), S.r q
def labelBits : ℕ := ∑ p : Fin S.L, S.r p
def labelCode (v : S.Label) : ℕ := ∑ p : Fin S.L, (bits (S.r p)).loc (v p) * 2 ^ S.off p
def labelOf (n : ℕ) : S.Label := fun p => OAI.PowerSaving.RAM.bitsOf (S.r p) (n / 2 ^ S.off p)
def labels : List S.Label := (List.range (2 ^ S.labelBits)).map S.labelOf

/-! ## Block states -/

abbrev BState := ℕ × ℕ × ℕ

def states (i : ℕ) : List BState :=
  (List.range (S.size i + 1)).flatMap fun s =>
    (List.range (B.forms i s).length).flatMap fun k =>
      (List.range (B.flips i s).length).map fun φ => (s, k, φ)

def colourAt (i : ℕ) (c : BState) (p : Fin S.L) (y : S.Letter p) : F :=
  dot (B.formAt i c.1 c.2.1 p) y + B.flipAt i c.1 c.2.2 p

def redCount (i : ℕ) (c : BState) (v : S.Label) : ℕ :=
  ((S.block i).filter fun p => colourAt S B i c p (v p) = 0).card

def srcOK (i : ℕ) (c : BState) (v : S.Label) : Bool :=
  redCount S B i c v == c.1 + target (S.size i) c.1

def dstOK (i : ℕ) (c : BState) (w : S.Label) : Bool :=
  redCount S B i c w == target (S.size i) c.1

/-! ## Tree nodes -/

/-- A tree node: a label and its block states so far. -/
abbrev Node := S.Label × List BState

/-- Level `i` of a tree whose states are filtered by `ok`. -/
def level (S : Shape) (B : S.Banks) (ok : ℕ → BState → S.Label → Bool) : ℕ → List S.Node
  | 0 => S.labels.map fun v => (v, [])
  | i+1 => (level S B ok i).flatMap fun n =>
      ((states S B i).filter fun c => ok i c n.1).map fun c => (n.1, n.2 ++ [c])

/-- Parent indices of level `i+1`, aligned with `level ok (i+1)`. -/
def parents (ok : ℕ → BState → S.Label → Bool) (i : ℕ) : List ℕ :=
  ((level S B ok i).zipIdx).flatMap fun ⟨n, e⟩ =>
    ((states S B i).filter fun c => ok i c n.1).map fun _ => e

/-! ## Flags -/

variable (m : ℕ)

/-- The half-column length `H = m + a`. -/
def H : ℕ := m + S.auxDim

/-- Flag of column position `q < 2H` for a node `(v, c)` expanded in block `i`:
an out-slot aux axis of block `i` with colour `want`. -/
def flag (want : F) (i : ℕ) (c : BState) (v : S.Label) (q : ℕ) : ℕ :=
  let q' := q % S.H m
  if h : m ≤ q' ∧ q' < m + S.auxDim then
    match S.auxIndex.symm ⟨q' - m, by omega⟩ with
    | .inl ⟨p, y⟩ =>
        if S.blk p = i ∧ colourAt S B i c p (v p + y.1) = want then 1 else 0
    | .inr _ => 0
  else 0

def flags (want : F) (i : ℕ) (c : BState) (v : S.Label) : Tape ℕ :=
  Tape.tab (2 * S.H m) (flag S B m want i c v)

/-- The descriptors of ingress level `i+1`. -/
def ingressLevel (i : ℕ) : Tape TreeBundleRAM.Descriptor.T :=
  let ok : ℕ → BState → S.Label → Bool := srcOK S B
  let ns := level S B ok (i+1)
  let ps := parents S B ok i
  Tape.tab ns.length fun e =>
    let n := ns.getD e (S.labelOf 0, [])
    (ps.getD e 0, flags S B m 1 i (n.2.getLastD (0,0,0)) n.1)

/-- The descriptors of egress level `i+1`: identity parents, red flags. -/
def egressLevel (i : ℕ) : Tape TreeBundleRAM.Descriptor.T :=
  let ok : ℕ → BState → S.Label → Bool := dstOK S B
  let ns := level S B ok (i+1)
  Tape.tab ns.length fun e =>
    let n := ns.getD e (S.labelOf 0, [])
    (e, flags S B m 0 i (n.2.getLastD (0,0,0)) n.1)

/-- The fold of egress level `i+1` into level `i`: every parent lists its children. -/
def egressFold (i : ℕ) : AdaptiveDFT.RectangleBankAccumulationRAM.Lists :=
  let ok : ℕ → BState → S.Label → Bool := dstOK S B
  let ps := parents S B ok i
  Tape.tab (level S B ok i).length fun e =>
    let kids := ((List.range ps.length).filter fun c => ps.getD c 0 == e)
    Tape.tab kids.length fun j => (0, kids.getD j 0)

end
end Multiscale.Shape


