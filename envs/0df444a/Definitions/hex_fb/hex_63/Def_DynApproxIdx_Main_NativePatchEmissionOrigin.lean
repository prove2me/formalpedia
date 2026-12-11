-- Prove2me | Definitions.hex_fb.hex_63.Def_DynApproxIdx_Main_NativePatchEmissionOrigin
-- name    : DynApproxIdx_Main_NativePatchEmissionOrigin
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T11:42:48.474288+00:00
-- url     : https://prove2.me/theorems/fb63bda0-397c-5de2-8a6f-4b8c0dae709e
-- title:
--   Local patch emission with dictionary provenance
-- statement:
--   The native local patch emission on the word RAM has all the guarantees of the raw patch emission, and in addition every record of the extended dictionary that lies below the old heap cursor is a record of the input dictionary.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_6a.hex_d4.Def_DynApproxIdx_Main_NativePatchEmission
import Definitions.hex_89.hex_dd.Def_DynApproxIdx_Main_NativeSpliceProvenance

namespace DynApproxIdx.Main.NativePatchEmissionOrigin
open DynBrooks RangeTree.RAM SignatureArena NativeNumericFormation NativeNumericBatch NativeInternedParsePass NumericParsePass
open OrderedNameTable NativeRunBoundaries NativePatchEmission
open SignatureProvenance (optional)

/-- Local patch emission on the word RAM, with the provenance of the emitted dictionary: every
record of the extended dictionary below the old cursor is a record of the input dictionary. -/
def Spec : Prop :=
  ∀ (σ bits B top src last : ℕ) (w : ℕ→ℕ) (side : ℕ→Bool) (mode : Pass) (a b : Edge) (xs : List ℕ) (t : Table)
    (L ss : List ParseSymbol) (left right : Option FragmentRow) (S : Finset ParseSymbol) (P : Program) (ω : ℕ → BitVec bits) (pc : ℕ) (c : Config bits),
    let cmd:=NativePatchEmission.program mode
    (8*(cmd.degree+1))*Nat.clog 2 (σ+3) ≤ bits → c.pc=pc → At P pc (cmd.emit.code pc) →
    Input (cap σ) B top src last w side mode a b xs t (observe c) → models t L → spells L xs ss →
    edgeMatches L a left → edgeMatches L b right → (∀ i z,L[i]?=some z → w i=z.spell.length) →
    (mode=Pass.pairs → ∀ i z,L[i]?=some z → (side i=true ↔ z∈S)) →
    let rows:=items mode side (logical mode a b xs)
    let n:=(narrow a b xs).length
    let N:=count t+n
    ∃ (steps words : ℕ) (L' : List ParseSymbol),steps≤(cmd.emit.size+2)*(work N n+7) ∧ words≤wordCharge N*n ∧
      let out:=run P ω c steps
      out.pc=pc+cmd.emit.size ∧ After (cap σ) B top last w side mode (logical mode a b xs) t words (observe out) ∧
      L <+: L' ∧ models (pack t rows).2 L' ∧ spells L' (pack t rows).1 (LocalParseSplice.emit (op mode S) left right ss) ∧
      L'.length≤L.length+n ∧ spans w rows (LocalParseSplice.emit (op mode S) left right ss) ∧ out.input=c.input ∧ out.output=c.output ∧
      (∀ j,j∈optional (observe out) 50 (pack t rows).2 → j<top → j∈optional (observe c) 50 t) ∧
      (∀ j,Outside 64 j → j∉registers → (j<top ∨ top+words≤j) → (j<(out.mem 61).toNat ∨ last≤j) → out.mem j=c.mem j) ∧
      (∀ j,j<steps → pc ≤ (run P ω c j).pc ∧ (run P ω c j).pc<pc+cmd.emit.size ∧ ¬ IsCompleted P (run P ω c j)) ∧
      ∀ j ≤ steps, (run P ω c j).coinPos=c.coinPos ∧ usedCells (run P ω c j)≤usedCells c+j

end DynApproxIdx.Main.NativePatchEmissionOrigin


