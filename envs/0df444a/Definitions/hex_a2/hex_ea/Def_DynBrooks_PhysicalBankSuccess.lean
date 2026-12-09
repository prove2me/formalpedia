-- Prove2me | Definitions.hex_a2.hex_ea.Def_DynBrooks_PhysicalBankSuccess
-- name    : DynBrooks_PhysicalBankSuccess
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T17:09:55.910919+00:00
-- url     : https://prove2.me/theorems/a2ea25ef-9488-5f17-9442-a2f584cd5b9c
-- title:
--   In-capacity semantic certificate for the fixed sparse-bank programs
-- statement:
--   For the two fixed physical insertion and erasure programs, semantic correctness and a logarithmic tick bound on in-capacity executions imply every externally observable input, output, coin, completion, resource, and capacity-failure guarantee of the compiler.
-- source:
--   Direct instruction-level silence and trace analysis, the installed capacity guard, and the original compact arena space bound. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4.

import Definitions.hex_8c.hex_de.Def_DynBrooks_InstalledBankGuard

namespace DynBrooks.PhysicalBankChanges

/-- The unrolled physical code makes only a fixed number of ancestor repairs.
This coefficient leaves room for the original linear live arena as well as all
words touched along an in-capacity logarithmic execution. -/
def timeFactor (R B : ℕ) : ℝ := ((10*(B+1)*(span R B+1) : ℕ):ℝ)

/-- A success certificate checks the concrete final word image, core-register
frame, reached continuation, instruction labels and a logarithmic tick bound.
The input/output and coin fields, noncompletion before the exit, all prefix
space bounds, and the entire unsuccessful branch follow independently. -/
def Successful (R B : ℕ) (grow : Bool) : Prop :=
  ∀ b<B, ∀ (P : Program) (e done w : ℕ) (ω : ℕ → BitVec w) (s : Config w) (cells : (ℕ × ℕ) →₀ BitVec w),
    1<w → s.pc=e → SharedBankStorage R B w cells s.mem → PackedCodeAt P e (code R B grow b e done) →
    (s.mem 8).toNat=payloadLane (sharedBankBase R B) b →
    let key := (s.mem 6).toNat
    let v := s.mem 10
    let old := cells (b,key)
    let newCells := cells.update (b,key) v
    let m := max cells.support.card newCells.support.card
    s.mem 20=old → (if grow then old=0 ∧ v≠0 else old≠0 ∧ v=0) → bankFits (sharedBankGuard R B) w newCells.support.card →
    ∃ t : ℕ, 0<t ∧ (run P ω s t).pc=done ∧ Nonempty (SharedBankStorage R B w newCells (run P ω s t).mem) ∧
      (∀ i<R, (run P ω s t).mem (packedCoreReg i)=s.mem (packedCoreReg i)) ∧
      (∀ u<t, e≤(run P ω s u).pc ∧ (run P ω s u).pc<e+(code R B grow b e done).length) ∧
      (t : ℝ) ≤ timeFactor R B*((Nat.clog 2 (m+2) : ℝ)+1)

end DynBrooks.PhysicalBankChanges


