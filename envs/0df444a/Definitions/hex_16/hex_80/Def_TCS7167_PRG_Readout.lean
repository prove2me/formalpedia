-- Prove2me | Definitions.hex_16.hex_80.Def_TCS7167_PRG_Readout
-- name    : TCS7167_PRG_Readout
-- status  : Definition
-- author  : @Brian Carpenter
-- created : 2026-12-14T06:18:11.452528+00:00
-- url     : https://prove2.me/theorems/16808fa0-b059-51ba-bb49-f7311edbe82f
-- title:
--   Uniform readout tests for a length-doubling pseudorandom generator
-- statement:
--   A uniform test gives the framed unary parameter, challenge word, and empty advice to a polynomial-time randomized sampler. It compares two words computed from the challenge, the sampler reply, or a literal by a fixed finite composition of deterministic polynomial-time maps. The same test is used at every input length. The two experiments use a generator output on a uniformly random seed and a uniform word of the same output length.
-- source:
--   O. Goldreich, pseudorandom generators survey, p. 8, length-doubling generator to one-way function argument, https://www.wisdom.weizmann.ac.il/~oded/PSX/prg00.pdf#page=8. The readout syntax specializes the distinguishing game to the TCS-7167 Atlas model, https://vaclavrozhon.github.io/atlas/index.html#TCS-7167.

import Definitions.hex_2a.hex_94.Def_TCS500_B_Foundations

namespace TCS7167PRG
open Atlas500.B
open scoped BigOperators
noncomputable section

/-- A deterministic readout after one uniform PPT sampler call. An ordinary
bit-valued decision can be tested by comparing the reply with [true].
Explicit FP postprocessing also lets a test check a proposed preimage. -/
inductive Readout where
  | challenge
  | reply
  | literal (value : Word)
  | compute (f : Word → Word) (cost : FP f) (arg : Readout)

def Readout.run (y z : Word) : Readout → Word
  | .challenge => y
  | .reply => z
  | .literal v => v
  | .compute f _ a => f (a.run y z)

def test (S : Sampler Word Word) (a b : Readout) (n : ℕ) (y : Word) : ℝ :=
  mean S id (tuple [unary n, y, []]) fun z => indicator (a.run y z = b.run y z)

/-- Proposed open premise. Each test fixes one sampler and two readouts for
all n. The only randomness after the challenge comes from the sampler. -/
def ExistsDoublingPRG : Prop :=
  ∃ G : Word → Word, FP G ∧ (∀ z, (G z).length = 2 * z.length) ∧
    ∀ S : Sampler Word Word, fastSampler id id S → ∀ a b : Readout,
      negligible (fun n =>
        |dollars n (fun x => test S a b n (G (List.ofFn x))) -
         dollars (2*n) (fun y => test S a b n (List.ofFn y))|)

end
end TCS7167PRG


