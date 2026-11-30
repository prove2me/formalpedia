-- Prove2me | Definitions.hex_03.hex_b1.Def_B66P0403
-- name    : B66P0403
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:30:18.612113+00:00
-- url     : https://prove2.me/theorems/03b1af5f-9626-5f53-bebf-4a85d0bc024c
-- title:
--   Block transcripts of zero-padded queries
-- statement:
--   Words have Boolean positions. A query consists of its prefix and its suffix; a whole transcript is the ordered sequence of query words, not just the sequence of yes/no answers.
-- source:
--   Formalized research result, inventory entry P04-03.

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic

namespace BlockTranscript
abbrev Word (n : ℕ) := Fin n → Bool
noncomputable def width (n : ℕ) := ⌊(Real.logb 2 (n:ℝ))^2⌋₊
abbrev Query (n w : ℕ) := Word (n-w) × Word w
def pad {n w : ℕ} (b : Word w) : Query n w := (fun _ => false,b)
def target (n w : ℕ) : Finset (Query n w) := Finset.univ.image pad
def pos {n w : ℕ} (j : Fin (n/w)) (i : Fin w) : Fin n :=
  (finProdFinEquiv (j,i)).castLE (Nat.div_mul_le_self n w)
def transcript {n w : ℕ} (x : Word n) (j : Fin (n/w)) : Query n w := pad (fun i => x (pos j i))
def transcripts (n w : ℕ) : Finset (Fin (n/w) → Query n w) := Finset.univ.image transcript
end BlockTranscript


