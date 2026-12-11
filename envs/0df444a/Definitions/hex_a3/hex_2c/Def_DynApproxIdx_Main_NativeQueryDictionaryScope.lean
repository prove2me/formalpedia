-- Prove2me | Definitions.hex_a3.hex_2c.Def_DynApproxIdx_Main_NativeQueryDictionaryScope
-- name    : DynApproxIdx_Main_NativeQueryDictionaryScope
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T02:33:31.056853+00:00
-- url     : https://prove2.me/theorems/a32c3418-0f7b-5f3e-9636-0ce0ebeb0d36
-- title:
--   Preserve the query dictionary across writes between its two source regions
-- statement:
--   A query dictionary confined to the permanent and transient source regions survives writes in the intervening sampler and raw-fallback storage.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_fc.hex_10.Def_DynApproxIdx_Main_NativeInternedPassProvenance

namespace DynApproxIdx.Main.NativeQueryDictionaryScope
open RangeTree.RAM SignatureArena SignatureProvenance
open OrderedNameTable (Table)

/-- Query names can reuse permanent nodes or allocate in the transient source
suffix. The intervening sampler and raw-fallback storage is outside this scope. -/
def Image (permanent transient : ℕ) (s : NatState) (r : ℕ) (t : Table) :=
  ∀p∈optional s r t,p+13 ≤ permanent ∨ transient ≤ p

def Spec : Prop :=
  (∀ (permanent transient B R top dst src : ℕ) (t : Table) (s d : NatState),
    optionPlaced B R top s src t → Image permanent transient s src t → d.mem dst=s.mem src →
    (∀i,128 ≤ i → i < permanent ∨ transient ≤ i ∧ i < top → d.mem i=s.mem i) →
    optionPlaced B R top d dst t ∧ Image permanent transient d dst t) ∧
  (∀ (permanent transient top : ℕ) (src dst : ℕ) (old new : Table) (s d : NatState),
    transient ≤ top → Image permanent transient s src old →
    (∀p,p∈optional d dst new → p < top → p∈optional s src old) →
    Image permanent transient d dst new) ∧
  (∀ (permanent transient B R src : ℕ) (t : Table) (s : NatState),
    optionPlaced B R permanent s src t → Image permanent transient s src t)
end DynApproxIdx.Main.NativeQueryDictionaryScope


