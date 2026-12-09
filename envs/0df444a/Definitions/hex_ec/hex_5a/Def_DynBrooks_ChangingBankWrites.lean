-- Prove2me | Definitions.hex_ec.hex_5a.Def_DynBrooks_ChangingBankWrites
-- name    : DynBrooks_ChangingBankWrites
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T16:35:38.819959+00:00
-- url     : https://prove2.me/theorems/ec5a206f-7f59-5d67-9078-9582c3b53b15
-- title:
--   Physical sparse-bank occupancy dispatch and support-changing mutation interface
-- statement:
--   A finite occupancy dispatch distinguishes insertion, erasure, stable emptiness and overwriting a present word. Dynamic input words never pass through a signed magnitude comparison. Components expose pointwise state and storage bounds and take prepared bank lane and dynamic operands in four assigned registers.
-- source:
--   Original shared sparse-bank physical control and mutation interface. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4.

import Definitions.hex_18.hex_88.Def_DynBrooks_SharedWriteKernel
import Definitions.hex_1f.hex_13.Def_DynBrooks_SharedBankOverwrite

namespace DynBrooks

open DynApproxIdx.Main

/-- The observable outcome and per-tick bounds for one raw finite-map update. -/
def bankWriteResult {w : ℕ} (R B : ℕ) (C : ℝ) (P : Program) (ω : ℕ → BitVec w) (s : Config w)
    (done : ℕ) (old newCells : (ℕ × ℕ) →₀ BitVec w) : Prop :=
  let z := old.support.card
  let z' := newCells.support.card
  let cap := bankFits (sharedBankGuard R B) w z ∧ bankFits (sharedBankGuard R B) w z'
  ((∀ n, ¬IsCompleted P (run P ω s n)) ∧ ¬cap) ∨ ∃ t : ℕ, 0<t ∧
    (run P ω s t).pc=done ∧ Nonempty (SharedBankStorage R B w newCells (run P ω s t).mem) ∧
    (∀ i<R, (run P ω s t).mem (packedCoreReg i)=s.mem (packedCoreReg i)) ∧
    (run P ω s t).input=s.input ∧ (run P ω s t).output=s.output ∧ (run P ω s t).coinPos=s.coinPos ∧
    (∀ u<t, ¬IsCompleted P (run P ω s u)) ∧
    (cap → (t : ℝ) ≤ C*((Nat.clog 2 (max z z'+2) : ℝ)+1)^2 ∧
      ∀ u≤t, LeReal (usedCells (run P ω s u)) (C*(1+max z z')))

/-- `grow=true` inserts a previously absent key. `grow=false` removes a present
one. The lane, full-width key, new value, and old value have been initialized in
registers 8, 6, 10 and 20, respectively. -/
structure ChangingBankWrites (R B : ℕ) where
  code : Bool → ℕ → ℕ → ℕ → Program
  span : ℕ
  w₀ : ℕ
  C : ℝ
  positive : 0≤C
  bound : ∀ grow b, b<B → ∀ entry done, (code grow b entry done).length ≤ span
  execute : ∀ grow b, b<B → ∀ (P : Program) (entry done w : ℕ) (ω : ℕ → BitVec w) (s : Config w)
    (cells : (ℕ × ℕ) →₀ BitVec w), w₀≤w → 1<w → s.pc=entry → SharedBankStorage R B w cells s.mem →
    PackedCodeAt P entry (code grow b entry done) → (s.mem 8).toNat=payloadLane (sharedBankBase R B) b →
    let key := (s.mem 6).toNat
    let value := s.mem 10
    let old := cells (b,key)
    s.mem 20=old → (if grow then old=0 ∧ value≠0 else old≠0 ∧ value=0) →
    bankWriteResult R B C P ω s done cells (cells.update (b,key) value)

/-- A signed test of two one-bit occupancy flags distinguishes increasing,
decreasing and stable support. Only an existing positive-over-positive write
falls through, and a zero-over-zero operation exits directly. -/
def bankOccupancyDispatch (grow erase done : ℕ) : Program :=
  [.one 0,.udiv 12 20 20,.udiv 14 10 10,.sub 16 12 14,.bltz 16 grow,
   .sub 16 14 12,.bltz 16 erase,.sub 16 12 0,.bltz 16 done]

end DynBrooks


