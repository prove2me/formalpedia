-- Prove2me | Definitions.hex_e3.hex_bb.Def_DynApproxIdx_Main_NativeSavedWordFrame
-- name    : DynApproxIdx_Main_NativeSavedWordFrame
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T23:24:25.190814+00:00
-- url     : https://prove2.me/theorems/e3bb764c-65e2-52d1-af9a-024ec0ef31e9
-- title:
--   Read and write an arbitrary word in a suspended build frame
-- statement:
--   The ordinary RAM reads and saves full-width virtual registers and stores the virtual program counter. Each actual fragment preserves the rest of the frame.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_00.hex_89.Def_DynApproxIdx_Main_CommandLink

namespace DynApproxIdx.Main.NativeSavedWordFrame
open DynBrooks RangeTree.RAM

def slot (base r : ℕ) := base+1+r
def address (r : ℕ) := Block.seq (constCode 6 (1+r)) (.prim (.add 6 6 63))
def fetch (r dst : ℕ) := Block.seq (address r) (.prim (.load dst 6))
def save (r src : ℕ) := Block.seq (address r) (.prim (.store 6 src))
def setPC (pc : ℕ) := Block.seq (constCode 2 pc) (.prim (.store 63 2))
def Frame {w : ℕ} (a b : State w) (except : List ℕ) :=
  a.input=b.input ∧ a.output=b.output ∧ ∀j,j∉except → b.mem j=a.mem j
def Fits {w : ℕ} (base r : ℕ) (s : State w) :=
  128 ≤ base ∧ slot base r < 2^w ∧ (s.mem 63).toNat=base

def Spec : Prop :=
  (∀ (w base r dst : ℕ) (s : State w),Fits base r s → dst < 6 →
    ∃ (cost : ℕ) (d : State w),cost ≤ (fetch r dst).size ∧ Exec (fetch r dst) s cost d ∧
      d.mem dst=s.mem (slot base r) ∧ Frame s d [6,7,dst]) ∧
  (∀ (w base r src : ℕ) (s : State w),Fits base r s → src < 6 →
    ∃ (cost : ℕ) (d : State w),cost ≤ (save r src).size ∧ Exec (save r src) s cost d ∧
      d.mem (slot base r)=s.mem src ∧ Frame s d [6,7,slot base r]) ∧
  (∀ (w base pc : ℕ) (s : State w),128 ≤ base → (s.mem 63).toNat=base → pc < 2^w →
    ∃ (cost : ℕ) (d : State w),cost ≤ (setPC pc).size ∧ Exec (setPC pc) s cost d ∧
      (d.mem base).toNat=pc ∧ Frame s d [2,3,base])
end DynApproxIdx.Main.NativeSavedWordFrame


