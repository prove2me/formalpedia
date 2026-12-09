-- Prove2me | Definitions.hex_ac.hex_8a.Def_DynBrooks_BankStepEncoding
-- name    : DynBrooks_BankStepEncoding
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T14:24:58.101564+00:00
-- url     : https://prove2.me/theorems/ac8ac9a3-3bb1-5e4b-96f2-4d774354d5c4
-- title:
--   Local instruction simulation certificate for a sparse-bank word RAM
-- statement:
--   A local simulation certificate relates a state at a physical word-RAM instruction boundary to the state of a machine with virtual sparse memory banks. The certificate preserves initial states, operation feeds, cumulative output and blocking reads. For address constant $E$, word width $w$ and occupied population $z$, define $$F(z)\;\Longleftrightarrow\;E+(E+1)(z+1)<2^{w-1}.$$ A nonblocked bank instruction must finish a positive instruction block with no intervening blocking read, or leave the machine permanently unable to complete after $F$ fails. If the two adjacent populations are $a,b$, put $z=\max(a,b)$. When $F$ holds at both boundaries, the block cost is at most $C(1+\lceil\log_2(z+2)\rceil)^2$ ticks and its peak space is at most $C(1+z)$. The same linear bound holds at an initial or already-blocked boundary.
-- source:
--   Original local-to-online compiler interface for the banked word-RAM model. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4.

import Definitions.hex_79.hex_02.Def_DynBrooks_SparseBankMachine

namespace DynBrooks

open DynApproxIdx.Main

def bankFits (E w z : ℕ) : Prop := E+(E+1)*(z+1) < 2^(w-1)

/-- A compiler represents each source boundary by a physical state. A single bank
instruction either reaches the next boundary with no intervening blocking read, or
enters a state from which no operation can complete because address capacity failed.
The latter condition is needed for output soundness on unbounded executions. -/
structure BankStepEncoding (L : BankProgram) (P : Program) (E : ℕ) (C : ℝ) (w : ℕ) where
  rel : BankConfig w → Config w → Prop
  init : ∀ inp, rel (bankInit w inp) (initConfig w inp)
  feed : ∀ {b s}, rel b s → ∀ inp, rel (bankFeed b inp) (DynBrooks.feed s inp)
  output : ∀ {b s}, rel b s → s.output = b.cpu.output
  completed : ∀ {b s}, rel b s → (IsCompleted P s ↔ BankCompleted L b)
  boundarySpace : ∀ {b s}, rel b s → LeReal (usedCells s) (C*(1+b.cells.support.card))
  advance : ∀ (ω : ℕ → BitVec w) {b s}, rel b s → ¬ BankCompleted L b →
    let b' := bankStep L ω b
    let j := b.cells.support.card
    let j' := b'.cells.support.card
    let cap := bankFits E w j ∧ bankFits E w j'
    ((∀ n, ¬ IsCompleted P (run P ω s n)) ∧ ¬cap) ∨
    ∃ t : ℕ, 0 < t ∧ rel b' (run P ω s t) ∧ (∀ u < t, ¬ IsCompleted P (run P ω s u)) ∧
      (cap → (t : ℝ) ≤ C*((Nat.clog 2 (max j j'+2) : ℝ)+1)^2 ∧
        ∀ u ≤ t, LeReal (usedCells (run P ω s u)) (C*(1+max j j')))

end DynBrooks


