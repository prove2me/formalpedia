-- Prove2me | Definitions.hex_a9.hex_20.Def_DynBrooks_InstalledInsertEntry
-- name    : DynBrooks_InstalledInsertEntry
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T18:21:08.175102+00:00
-- url     : https://prove2.me/theorems/a9209026-bf7e-5288-99fd-c2bb9db5ea17
-- title:
--   The complete native insertion preamble reaches the correct arm with exact updated counts and untouched bank data
-- statement:
--   For every in-capacity insertion in the original word-RAM program, the verified entry first checks capacity, resolves the odd directory, updates both population counters and dispatches to the correct fresh- or existing-page arm. The target key and value, virtual payloads in every bank, all positive rows, the rest of the physical directory and the other counters are preserved. The real placement of both arms and the final sentinel cleanup is proved.
-- source:
--   Word-level correctness of the common entry prefix for both alternatives in the fixed insertion program. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4.

import Definitions.hex_7d.hex_f7.Def_DynBrooks_InstalledBankBranches
import Definitions.hex_8c.hex_de.Def_DynBrooks_InstalledBankGuard
import Definitions.hex_d6.hex_53.Def_DynBrooks_InstalledBankMetadata
import Definitions.hex_1a.hex_5e.Def_DynBrooks_SharedBankWritePlan

namespace DynBrooks.PhysicalBankChanges

/-- The two concrete arms and their entry labels in the original emitted insert. -/
def existingArm (R B b : ℕ) := (payloadUpdate R B b).seq (repair R B b (row R B))
def newArm (R B b : ℕ) := RelocatableBankBlock.chain [allocate R B,payloadUpdate R B b,repairAll R B (row R B)]
def existingEntry (R B b e : ℕ) := e+(guard R B).size+(identify R B).size+(counterUpdate R b true).size+4
def newEntry (R B b e : ℕ) := existingEntry R B b e+(existingArm R B b).size+1
def insertJoin (R B b e : ℕ) := newEntry R B b e+(newArm R B b).size

/-- All state at either real insertion arm, including the updated global and
per-bank counts. The source bank state at entry is only disturbed in the
explicit working cells, two counts, and two transient sentinel fields. -/
def InsertPrepared {w} (R B b : ℕ) (s d : Config w) (cells : (ℕ×ℕ) →₀ BitVec w)
    (st : SharedBankStorage R B w cells s.mem) : Prop :=
  let k := (s.mem 6).toNat
  let q := directorySlot k
  let after := cells.update (b,k) (s.mem 10)
  let A := packedPageField (sharedBankBase R B) (sharedBankStride B)
  d.mem 6=s.mem 6 ∧ d.mem 10=s.mem 10 ∧
  d.mem (row R B)=BitVec.ofNat w (pageNumber st.pages q) ∧ (d.mem (bucket R B)).toNat=q ∧
  d.mem 28=BitVec.ofNat w after.support.card ∧ d.mem 30=s.mem 30 ∧
  (∀ a<B,d.mem (packedCountReg R a)=BitVec.ofNat w (bankPopulation after a)) ∧
  BankPayloadView (sharedBankBase R B) B d cells ∧
  (∀ a,a%2=1 → d.mem a=s.mem a) ∧ (∀ j,0<j → ∀ g,g<sharedBankStride B → d.mem (A j g)=s.mem (A j g)) ∧
  ∀ a,a∉({0,2,4,8,12,14,18,28,packedCountReg R b,row R B,bucket R B}:Finset ℕ) → d.mem a=s.mem a

/-- Physical insertion success prelude and machine-checked placements for
both alternatives, the skip jump and the final sentinel cleanup. -/
def InstalledInsertEntrySpec : Prop :=
  ∀ (R B b e done w : ℕ) (P : Program) (ω : ℕ → BitVec w) (s : Config w)
    (cells : (ℕ×ℕ) →₀ BitVec w) (st : SharedBankStorage R B w cells s.mem),
    let k := (s.mem 6).toNat
    let q := directorySlot k
    let v := s.mem 10
    2 ≤ w → b<B → s.pc=e → PackedCodeAt P e (code R B true b e done) → cells (b,k)=0 → v≠0 →
    bankFits (sharedBankGuard R B) w (cells.update (b,k) v).support.card →
    PackedCodeAt P (existingEntry R B b e) ((existingArm R B b).emit (existingEntry R B b e)) ∧
    P[existingEntry R B b e+(existingArm R B b).size]?=some (.jmp (insertJoin R B b e)) ∧
    PackedCodeAt P (newEntry R B b e) ((newArm R B b).emit (newEntry R B b e)) ∧
    PackedCodeAt P (insertJoin R B b e) ((finish R B done).emit (insertJoin R B b e)) ∧
    ∃ t : ℕ, t ≤ (guard R B).size+(identify R B).size+(counterUpdate R b true).size+4 ∧
      let d := run P ω s t
      d.pc=(if q∈st.pages then existingEntry R B b e else newEntry R B b e) ∧
      InsertPrepared R B b s d cells st ∧
      ∀ u<t,e ≤ (run P ω s u).pc ∧ (run P ω s u).pc<existingEntry R B b e

end DynBrooks.PhysicalBankChanges


