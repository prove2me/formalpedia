-- Prove2me | Definitions.hex_d5.hex_d2.Def_DynApproxIdx_Main_NativeInitialWindow
-- name    : DynApproxIdx_Main_NativeInitialWindow
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T14:38:32.936848+00:00
-- url     : https://prove2.me/theorems/d5d298fb-10ff-5ecf-82d7-255a19ee4938
-- title:
--   Stable initial memory and first insertion at the fixed-scale gate
-- statement:
--   The initialized heap image is stable under changes to the counter and registers. For a restricted workload, whenever a current operation has empty prior edit history, it is the first insertion at position zero. The initial reserve
--   $$X\ge192+5H$$
--   for $H$ initialized parse rows covers the dispatcher and gate memory under the stated ledger bounds, with 32 cells available for setup. The gated configuration carries the operands and initialized roots and has a zero heap suffix.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale word-RAM construction for Sections 3 and 9 and Appendix B.

import Definitions.hex_94.hex_ee.Def_DynApproxIdx_Main_NativeGoodHandlerCoreWindow

namespace DynApproxIdx.Main.NativeInitialWindow
open DynBrooks
open FixedScaleController (header directory levels firstSource Initialized observe)
open FixedScaleDispatch (overhead)
open NativeAssembleCoinFixedScale (Handoff)
open NativeDirectFixedScaleInvariant (Image Stable Invariant editHistory)
open NativeGoodHandlerCoreWindow (AfterGate)
open NativeRejectedHardQuery (flagCell gateTime)
open NativeCellCountFrame (cellsIn)

/-- Keep the entire initialized heap except the counter, which the
outer invariant tracks separately. This branch is used until the first edit. -/
def image {w : ℕ} (b p k s : ℕ) : Image w := fun es ts coins m =>
  es = [] ∧ ts = [] ∧ coins = 0 ∧
  ∃ z : Config w, Initialized b p k s (observe (initConfig w [k,s])) (observe z) ∧
    ∀ j, 128 ≤ j → j ≠ header+2 → m j = z.mem j

/-- The first insertion arrives at the handler with its two operands,
the initialized roots and the entire unused heap still zero. -/
structure Ready {w : ℕ} (b s k a : ℕ) (c : Config w) : Prop where
  input : c.input = []
  coins : c.coinPos = 0
  tag : (c.mem 4).toNat = 0
  position : (c.mem 45).toNat = 0
  letter : (c.mem 46).toNat = a
  threshold : (c.mem header).toNat = k
  scale : (c.mem (header+1)).toNat = s
  counter : (c.mem (header+2)).toNat = 0
  length : (c.mem (header+3)).toNat = 0
  dictionary : (c.mem (header+9)).toNat = 0
  root : (c.mem directory).toNat = 0
  flag : (c.mem flagCell).toNat = 0
  free : ∀ j, directory+5*levels b s ≤ j → c.mem j = 0

/-- The extra 32 cells in firstSource are available for the setup stores.
For any larger ledger budget X, the same statement applies unchanged. -/
def Entry : Prop :=
  ∀ (w b p k s entry upd hard i M X E C : ℕ) (σ : List Op) (o : Op)
    (space : ℝ) (v : Config w),
    1 ≤ k → RestrictedSeq k s σ → σ[i]? = some o →
    image b p k s (editHistory σ i) (textAt σ i) v.coinPos v.mem →
    (v.mem (header+2)).toNat = i →
    firstSource b s ≤ X → overhead ≤ C → gateTime ≤ C →
    ((129+X+σ.length*E+2*M+8+C : ℕ) : ℝ) ≤ space →
    i = 0 ∧ LeReal (usedCells v + overhead) space ∧
    ∃ a : ℕ, o = .ins 0 a ∧ a ≤ maxWord σ ∧
      ∀ u, Handoff entry upd hard k i o (textAt σ i) space v u →
        LeReal (usedCells u + gateTime) space ∧
        ∀ pc c, AfterGate u c pc →
          Ready b s k a c ∧ c.output = v.output ∧
          (∀ A, cellsIn c.mem A + 32 ≤ (X : ℕ∞)) ∧
          (∀ (n : ℕ∞), n ≤ usedCells c + C → LeReal n space)

def Spec : Prop :=
  (∀ w b p k s, Stable (image (w:=w) b p k s)) ∧
  (∀ w b p k s (z : Config w),
    Initialized b p k s (observe (initConfig w [k,s])) (observe z) →
    image b p k s [] [] 0 z.mem) ∧
  (∀ w b p k s es ts coins (m : ℕ → BitVec w),
    image b p k s es ts coins m → (m flagCell).toNat = 0) ∧
  (∀ b s, 2 ≤ s → firstSource b s ≤ (192+30*(b+16))*s) ∧ Entry

end DynApproxIdx.Main.NativeInitialWindow


