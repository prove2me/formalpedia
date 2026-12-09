-- Prove2me | Definitions.hex_18.hex_88.Def_DynBrooks_SharedWriteKernel
-- name    : DynBrooks_SharedWriteKernel
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T16:18:17.944422+00:00
-- url     : https://prove2.me/theorems/18885cb1-96ab-50b2-969e-8a2a17d84212
-- title:
--   Raw full-width word write and static source mutation prefixes
-- statement:
--   A relocatable update subroutine for the shared packed sparse-bank storage. Registers 6 and 10 hold the key and its new value. The source put prefix prepares those registers from static or dynamic inputs. The pop prefix detects an empty bank, or decodes the root minimal key and supplies zero. The subroutine specifies exact finite-support update, capacity failure, quantitative execution bounds, and preservation of external machine state.
-- source:
--   Original packed sparse-bank source operand and raw storage interface. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4.

import Definitions.hex_4b.hex_30.Def_DynBrooks_SharedBankStorage

namespace DynBrooks

open DynApproxIdx.Main

/-- A raw, relocatable store has a statically named bank, an arbitrary full-width
key in register 6, and the new word in register 10. Its sole logical effect is a
finite-map write. The source put/pop interpretation and all operand preparation
are external to this kernel. -/
structure SharedWriteKernel (R B : ℕ) where
  code : ℕ → ℕ → ℕ → Program
  span : ℕ
  w₀ : ℕ
  C : ℝ
  positive : 0 ≤ C
  bound : ∀ b<B, ∀ entry done, (code b entry done).length ≤ span
  execute : ∀ b<B, ∀ (P : Program) (entry done w : ℕ) (ω : ℕ → BitVec w) (s : Config w)
    (cells : (ℕ × ℕ) →₀ BitVec w), w₀ ≤ w → s.pc=entry → SharedBankStorage R B w cells s.mem →
    PackedCodeAt P entry (code b entry done) →
    let newCells := cells.update (b,(s.mem 6).toNat) (s.mem 10)
    let z := cells.support.card
    let z' := newCells.support.card
    let cap := bankFits (sharedBankGuard R B) w z ∧ bankFits (sharedBankGuard R B) w z'
    ((∀ n, ¬IsCompleted P (run P ω s n)) ∧ ¬cap) ∨ ∃ t : ℕ, 0<t ∧
      (run P ω s t).pc=done ∧ Nonempty (SharedBankStorage R B w newCells (run P ω s t).mem) ∧
      (∀ i<R, (run P ω s t).mem (packedCoreReg i)=s.mem (packedCoreReg i)) ∧
      (run P ω s t).input=s.input ∧ (run P ω s t).output=s.output ∧ (run P ω s t).coinPos=s.coinPos ∧
      (∀ u<t, ¬IsCompleted P (run P ω s u)) ∧
      (cap → (t : ℝ) ≤ C*((Nat.clog 2 (max z z'+2) : ℝ)+1)^2 ∧
        ∀ u≤t, LeReal (usedCells (run P ω s u)) (C*(1+max z z')))

def sharedRootAddr (R B b : ℕ) : ℕ :=
  packedPageField (sharedBankBase R B) (sharedBankStride B) 1 (sharedCacheField B b)

/-- A missing key deletion makes no call to the general write kernel. A nonempty
pop de-complements the root minimum, supplies a zero new word, and then uses the
same raw finite-map write as an ordinary source put. -/
def sharedPopPrefix (R B b done : ℕ) : Program :=
  [.one 0,.sub 2 (packedCountReg R b) 0,.bltz 2 done,.sub 10 0 0,.sub 4 10 0,
    .bxor 6 (sharedRootAddr R B b) 4]

def sharedPutPrefix (key : BankKey) (src : ℕ) : Program :=
  packedReadKey key ++ [.bor 10 (packedCoreReg src) (packedCoreReg src)]

end DynBrooks


