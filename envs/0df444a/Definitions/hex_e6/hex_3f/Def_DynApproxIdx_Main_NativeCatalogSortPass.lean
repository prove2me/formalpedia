-- Prove2me | Definitions.hex_e6.hex_3f.Def_DynApproxIdx_Main_NativeCatalogSortPass
-- name    : DynApproxIdx_Main_NativeCatalogSortPass
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:38:09.907027+00:00
-- url     : https://prove2.me/theorems/e63f5e23-51df-535e-8dc8-c0eda1ab2998
-- title:
--   Run a full bottom-up merge pass over physical catalog references
-- statement:
--   The RAM reads the pass width and remaining length, merges each adjacent pair into the other buffer, and stops at the actual array end. The pass is a permutation of the input and uses time linear in the number of references and the comparison budget.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Compact terminal errata catalog construction.

import Definitions.hex_9f.hex_ae.Def_DynApproxIdx_Main_NativeMergeCatalog

namespace DynApproxIdx.Main.NativeCatalogSortPass
open RangeTree.RAM NativeNumericFormation NativeMergeCatalog
open RangeTree.RAM.Expr (reg)
open NativeRopePrefix (value)

def source := value 13
def target := value 14
def lengthInput := value 15
def widthInput := value 16
def offset := value 17
def restLength := lengthInput-offset
def leftLength := Expr.bin .min widthInput restLength
def rightLength := Expr.bin .min widthInput (source+lengthInput-reg 61)
def prepare := cmds [.set 60 (source+offset),.set 62 (reg 60+leftLength),.set 61 (reg 62),.set 63 (reg 61+rightLength),NativeRopePrefix.put 12 (target+offset)]
def next := NativeRopePrefix.put 17 (.bin .min lengthInput (offset+2*widthInput))
def step (cmp : Cmd) := Cmd.seq prepare (.seq (NativeMergeCatalog.program cmp) next)
def loop (cmp : Cmd) := Cmd.whileLt offset lengthInput (step cmp)
def pass (cmp : Cmd) := Cmd.seq (NativeRopePrefix.put 17 0) (loop cmp)

def control (m : Model) (j : ℕ) := m.g+12 ≤ j ∧ j < m.g+18

def Fit (m : Model) (src dst n : ℕ) := 128 ≤ m.g ∧ m.g+18 < m.R ∧ 128 ≤ src ∧ 128 ≤ dst ∧ src+n < m.R ∧ dst+n < m.R ∧
  (src+n ≤ dst ∨ dst+n ≤ src) ∧ (src+n ≤ m.g+12 ∨ m.g+18 ≤ src) ∧ (dst+n ≤ m.g+12 ∨ m.g+18 ≤ dst) ∧
  (∀j,src ≤ j → j < src+n → m.held j ∧ m.writable j) ∧ (∀j,dst ≤ j → j < dst+n → m.held j ∧ m.writable j) ∧
  (∀j,control m j → m.held j ∧ m.writable j) ∧ m.writable 62 ∧ m.writable 63

def Ready (m : Model) (src dst n width pos : ℕ) (s : NatState) :=
  m.valid s ∧ s.mem 6=m.g ∧ s.mem (m.g+13)=src ∧ s.mem (m.g+14)=dst ∧ s.mem (m.g+15)=n ∧ s.mem (m.g+16)=width ∧ s.mem (m.g+17)=pos

def paired (m : Model) (w : ℕ) (xs : List ℕ) : List ℕ :=
  if _h : 0 < w ∧ 0 < xs.length then
    m.merge (xs.take w) ((xs.drop w).take w) ++ paired m w (xs.drop (2*w))
  else xs
termination_by xs.length
decreasing_by simp only [List.length_drop];omega

def Frame (m : Model) (dst size : ℕ) (s d : NatState) :=
  ∀j,m.held j → 128 ≤ j → ¬control m j → outside dst size j → d.mem j=s.mem j

def Spec := (∀ (m : Model) (src dst n width pos : ℕ) (xs : List ℕ) (s : NatState),Stable m → Oracle m →
    Fit m src dst n → 0 < width → width ≤ n → pos ≤ n → xs.length=n-pos →
    Ready m src dst n width pos s → wordsAt s.mem (src+pos) xs → (∀i∈xs,i < m.R) →
    ∃ (cost endPos : ℕ) (d : NatState),cost ≤ 1+(m.budget+15)*xs.length ∧ BEval m.R (loop m.compare) s cost d ∧
      n ≤ endPos ∧ Ready m src dst n width endPos d ∧ wordsAt d.mem (dst+pos) (paired m width xs) ∧
      d.input=s.input ∧ d.output=s.output ∧ Frame m (dst+pos) xs.length s d) ∧
  (∀ cmp,cmp.room → (pass cmp).room) ∧ ∀m w xs,(paired m w xs).Perm xs
end DynApproxIdx.Main.NativeCatalogSortPass


