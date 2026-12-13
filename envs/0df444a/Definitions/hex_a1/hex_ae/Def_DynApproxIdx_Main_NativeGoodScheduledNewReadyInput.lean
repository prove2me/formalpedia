-- Prove2me | Definitions.hex_a1.hex_ae.Def_DynApproxIdx_Main_NativeGoodScheduledNewReadyInput
-- name    : DynApproxIdx_Main_NativeGoodScheduledNewReadyInput
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T02:16:50.617207+00:00
-- url     : https://prove2.me/theorems/a1aecdaf-f1c9-51e4-a321-69d16f5f2aff
-- title:
--   Scheduled new-side loader input from layout and bank capacity
-- statement:
--   For every scheduled phase, the phase-adjusted fallback bank preserves the new source span and supplies the source charge and nine-word row capacities. Given the remaining post-publication layout facts, these bounds assemble all fields of the native patch-window loader input.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Composition of the accepted non-circular scheduled new-side capacity theorem with the explicit loader-input structure.

import Definitions.hex_0a.hex_0b.Def_DynApproxIdx_Main_NativeGoodScheduledNewReadyCapacity

namespace DynApproxIdx.Main.NativeGoodScheduledNewReadyInput
open NativeGoodScheduledNewReadyCapacity NativeExecuteEditLayer NativeExecutePatchPair
open NativePatchWindowLoad NativeRunBoundaries NativeNumericBatch OrderedNameTable
open NumericParsePass FixedScaleController NativeGoodFallbackPatchBankWindow
open NativeEnterRejectedMode DualPatchFringes SignatureArena NativeNumericFormation

/-- The post-publication layout facts other than the two bank-capacity inequalities. -/
def Layout (R B top last U src root : ℕ) (w : ℕ → ℕ) (side : ℕ → Bool)
    (mode : Pass) (a b : Edge) (xs : List ℕ) (t : Table) (s : RangeTree.RAM.NatState) : Prop :=
  157 < R ∧
  (s.mem (header + 10) = B ∧ s.mem (header + 8) = top ∧
    s.mem (header + 9) = root ∧ s.mem (limitField .new) = last) ∧
  src = U - 3 * a.toList.length ∧ 131 ≤ U ∧
  (B^3 < R ∧ B < R ∧ 2 < B) ∧ 128 ≤ top ∧ last < R ∧
  ((narrow a b xs).length < B ∧ (∀ x ∈ narrow a b xs, x < B) ∧
    NativeNumericFormation.mass w (narrow a b xs) < R ∧ count t + (narrow a b xs).length + 1 < R) ∧
  optionPlaced B R top (s.put 50 root) 50 t ∧
  (mode = Pass.runs → (expanded a b xs).length < B ∧
    NativeNumericFormation.mass w (expanded a b xs) < R ∧ s.mem 62 = extra a ∧ s.mem 63 = extra b)

/-- A scheduled phase-adjusted bank turns the old publication and a concrete new-side layout
into the complete loader input for the replacement patch. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (b s power σ B top root H rawOld rawNew fallbackU : ℕ)
    (e : ℕ → Edges) (x y : ℕ → WindowData)
    (w : ℕ → ℕ → ℕ) (side : ℕ → ℕ → Bool)
    (t : ℕ → OrderedNameTable.Table) (L : ℕ → List ParseSymbol)
    (c : ℕ → DynBrooks.Config bits) (words start root' : ℕ → ℕ)
    (L' : ℕ → List ParseSymbol) (g : ℕ → RangeTree.RAM.NatState)
    (d : ℕ → DynBrooks.Config bits) (lower : ℕ → Edge),
    2 ≤ s → count (t 0) ≤ 8*s → 1 ≤ power → rawOld+rawNew ≤ 1 → H ≤ 6*(b+16)*s →
    10*b+100 ≤ power → arenaSize b power s+1 ≤ fallbackU →
    (∀ j, j < H → top+words j ≤ arenaSize b power s) →
    (∀ j, j < H → lower j = (e j).lower) →
    (∀ j, j < H → Ready σ B top root .old (e j) (x j) (w j) (side j) (t j) (L j) (c j)) →
    (∀ j, j < H → Published σ B top (words j) (start j) (root' j) (e j) (x j) .old
      (w j) (side j) (t j) (L j) (L' j) (g j) (d j)) →
    (∀ j, j+1 < H → t (j+1) = (pack (t j) ((x j).rows (e j) (side j))).2) →
    (∀ j, j < H → (x j).text.length ≤ rawOld+2*j) →
    (∀ j, j < H → (y j).size (e j) ≤ rawNew+2*j+2) →
    (∀ j, j < H → (e j).lower.toList.length ≤ 1 ∧ (e j).upper.toList.length ≤ 1) →
    (∀ j, j < H → 157 < top ∧ 157 < start j) →
    ∀ j, j < H → ∀ p : Plan, e j = p.edges → y j = p.right →
      p.current.U = arenaSize b power s → p.current.pass = j →
      p.bank = NativeGoodFallbackPatchBankWindow.bank (arenaSize b power s) fallbackU j →
      p.newMiddle = middle fallbackU → p.after.length ≤ rawNew+2*j →
      WindowFrame .old top (words j) (start j) p.left.limit (c j) (d j) →
      DualPatchFringes.span (SignatureArena.observe (c j)).mem (NativePatchWindowLoad.startField .new)
        p.newMiddle (w j) (side j) p.edges.lower p.edges.upper p.after →
      Layout (RangeTree.RAM.cap σ) p.radix (top+words j) p.right.limit p.newMiddle p.right.source (root' j)
        (w j) (side j) p.edges.mode p.edges.lower p.edges.upper p.after
        (pack (t j) ((x j).rows (e j) (side j))).2 (SignatureArena.observe (d j)) →
      NativePatchWindowLoad.Input (RangeTree.RAM.cap σ) p.radix (top+words j) p.right.limit p.newMiddle p.right.source (root' j)
        .new (w j) (side j) p.edges.mode p.edges.lower p.edges.upper p.after
        (pack (t j) ((x j).rows (e j) (side j))).2 (SignatureArena.observe (d j))

end DynApproxIdx.Main.NativeGoodScheduledNewReadyInput


