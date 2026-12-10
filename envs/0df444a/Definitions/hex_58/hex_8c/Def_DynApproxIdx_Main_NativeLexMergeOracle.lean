-- Prove2me | Definitions.hex_58.hex_8c.Def_DynApproxIdx_Main_NativeLexMergeOracle
-- name    : DynApproxIdx_Main_NativeLexMergeOracle
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:37:14.340349+00:00
-- url     : https://prove2.me/theorems/588c1f78-c6f5-5942-a217-c45a732b72ea
-- title:
--   Connect the physical catalog comparator to the native merge routine
-- statement:
--   The merge comparison reads both current catalog references and returns their lexicographic order bit. Its cost and physical frame meet the merge routine's requirements.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Compact terminal errata catalog construction.

import Definitions.hex_9f.hex_ae.Def_DynApproxIdx_Main_NativeMergeCatalog

namespace DynApproxIdx.Main.NativeLexMergeOracle
open RangeTree.RAM NativeLexCatalogOrder NativeMergeCatalog

structure Input (back : Bool) (σ h q bound depth : ℕ) (name : ParseSymbol→ℕ) (inv : ℕ→ParseSymbol) (m : Model) : Prop where
  wordCap : m.R=cap σ
  code : m.compare=NativeLexCatalogOrder.program back
  protections : ∀j,m.kept j → NativeRopePrefix.saved m.g h q j ∧ j∉NativeLexCatalogOrder.writes m.g
  stable : ∀ (s d : NatState),m.valid s → (∀j,m.kept j → d.mem j=s.mem j) → m.valid d
  decode : ∀ (s : NatState) (l r x y : ℕ),m.valid s → s.mem 6=m.g → s.mem 60=l → s.mem 61=r →
    128  ≤  l → l < m.R → 128  ≤  r → r < m.R → s.mem l=x → s.mem r=y → x < m.R → y < m.R →
    ∃ (a b : Key),a.text back=m.key x ∧ b.text back=m.key y ∧
      NativeLexCatalogOrder.Input back (cap σ) m.g l r a b s ∧
      WorkLayout back σ m.g h q bound depth name inv a b s ∧ 21+(bound+4)*(a.slices.length+b.slices.length) ≤ m.budget

def Spec := ∀ (back : Bool) (σ h q bound depth : ℕ) (name : ParseSymbol→ℕ) (inv : ℕ→ParseSymbol) (m : Model),
  Input back σ h q bound depth name inv m → Oracle m ∧ m.compare.room
end DynApproxIdx.Main.NativeLexMergeOracle


