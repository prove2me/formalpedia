-- Prove2me | Definitions.hex_0e.hex_5a.Def_DynApproxIdx_Main_NativeExecutePatchPairOrigin
-- name    : DynApproxIdx_Main_NativeExecutePatchPairOrigin
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T11:48:11.41561+00:00
-- url     : https://prove2.me/theorems/0e5aa6bf-22b1-5dbf-8217-7796d057c54b
-- title:
--   Old and new patch windows with dictionary provenance
-- statement:
--   If the input dictionary's records lie at or above cell 160 and the new window is ready after every provenance-preserving publication of the old window, then emitting both windows publishes them as before, the output dictionary is placed at the published root on the final memory with all records at or above cell 158, and its records below the old cursor are records of the input dictionary.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_0a.hex_fb.Def_DynApproxIdx_Main_NativeExecutePatchPair
import Definitions.hex_89.hex_dd.Def_DynApproxIdx_Main_NativeSpliceProvenance

namespace DynApproxIdx.Main.NativeExecutePatchPairOrigin
open DynBrooks RangeTree.RAM SignatureArena NativePatchWindowLoad NativeRunBoundaries NativeInternedParsePass
open NativeNumericFormation NativeNumericBatch NativePatchEmission NumericParsePass OrderedNameTable NativeExecutePatchPair
open SignatureProvenance (optional)

/-- Readiness of the new window after any publication of the old window whose dictionary keeps
the provenance of its records below the cursor. -/
def ReadyAfterOld {bits : ℕ} (σ B top root : ℕ) (e : Edges) (x y : WindowData) (w : ℕ→ℕ) (side : ℕ→Bool)
    (t : Table) (L : List ParseSymbol) (before : Config bits) :=
  ∀ (words start root' : ℕ) (L' : List ParseSymbol) (g : NatState) (d : Config bits),
    Published σ B top words start root' e x .old w side t L L' g d → WindowFrame .old top words start x.limit before d →
    let t':=(pack t (x.rows e side)).2
    (∀ j∈optional g 50 t',j<top → j∈optional ((SignatureArena.observe before).put 50 root) 50 t) →
    Ready σ B (top+words) root' .new e y w side t' L' d ∧
    top+words+wordCharge (count t'+y.size e)*(y.size e) ≤ start ∧
    (x.limit ≤ y.source ∨ y.limit ≤ start)

/-- Both patch windows, emitted and published, with dictionary provenance: if the input
dictionary's records lie at or above cell 160, the output dictionary is placed at the published
root on the final memory, its records lie at or above cell 158, and those below the old cursor
are records of the input dictionary. -/
def Spec := ∀ (σ bits B top root pc : ℕ) (e : Edges) (x y : WindowData) (w : ℕ→ℕ) (side : ℕ→Bool)
    (t : Table) (L : List ParseSymbol) (P : Program) (ω : ℕ→BitVec bits) (c : Config bits),
  Ready σ B top root .old e x w side t L c → ReadyAfterOld σ B top root e x y w side t L c →
  (∀ j∈optional ((SignatureArena.observe c).put 50 root) 50 t,160 ≤ j) →
  WordWidth σ bits e → At P pc (code pc e.mode) → c.pc=pc →
  ∃ (cost wo wn startOld startNew rootOld rootNew : ℕ) (L' L'' : List ParseSymbol) (gOld gNew : NatState) (u : Config bits),
    let t':=(pack t (x.rows e side)).2
    let t'':=(pack t' (y.rows e side)).2
    cost ≤ NativeExecutePatchWindow.budget .old e.mode (count t+x.size e) (x.size e)+
      NativeExecutePatchWindow.budget .new e.mode (count t'+y.size e) (y.size e) ∧
    let d:=run P ω c cost
    d.pc=endAt pc e.mode ∧
    Published σ B top wo startOld rootOld e x .old w side t L L' gOld u ∧
    Published σ B (top+wo) wn startNew rootNew e y .new w side t' L' L'' gNew d ∧
    optionPlaced B (cap σ) (top+wo+wn) ((SignatureArena.observe d).put 50 rootNew) 50 t'' ∧
    (∀ j∈optional ((SignatureArena.observe d).put 50 rootNew) 50 t'',j<top → j∈optional ((SignatureArena.observe c).put 50 root) 50 t) ∧
    (∀ j∈optional ((SignatureArena.observe d).put 50 rootNew) 50 t'',158 ≤ j) ∧
    (d.mem (startField .old)).toNat=startOld ∧ (d.mem (startField .old+1)).toNat=(x.rows e side).length ∧
    wordsAt (SignatureArena.observe d).mem startOld (named w t (x.rows e side)) ∧ d.input=c.input ∧ d.output=c.output ∧
    (∀i,128 ≤ i → (i < top ∨ top+wo+wn ≤ i) → (i < startOld ∨ x.limit ≤ i) → (i < startNew ∨ y.limit ≤ i) →
      i≠NativePatchWindowCommit.topField → i≠NativePatchWindowCommit.rootField → i≠startField .old → i≠startField .old+1 →
      i≠startField .new → i≠startField .new+1 → d.mem i=c.mem i) ∧
    (∀i < cost,¬IsCompleted P (run P ω c i)) ∧ ∀i ≤ cost,(run P ω c i).coinPos=c.coinPos ∧ usedCells (run P ω c i) ≤ usedCells c+↑cost
end DynApproxIdx.Main.NativeExecutePatchPairOrigin


