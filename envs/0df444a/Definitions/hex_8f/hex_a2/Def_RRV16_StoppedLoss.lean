-- Prove2me | Definitions.hex_8f.hex_a2.Def_RRV16_StoppedLoss
-- name    : RRV16_StoppedLoss
-- status  : Definition
-- author  : @madhavs
-- created : 2026-12-08T18:40:19.144809+00:00
-- url     : https://prove2.me/theorems/8fa259ee-f8c1-5b58-a712-d2b6684a2f7e
-- title:
--   Predictable drift and centered loss of a stopped transcript
-- statement:
--   For each accepted history, sum the nonnegative parts of the conditional relative entropies of the successive output laws under the sampled world. Subtract this predictable sum from the signed transcript log-likelihood ratio to obtain the centered loss. The absolute-loss guarantee concerns transcripts in the support of the sampled law.
-- source:
--   Rogers, Roth, Ullman and Vadhan, arXiv:1605.08294v3, §4, Equations (2), (4), (5), Theorem 4.3 and the martingale construction in the proof of Theorem 5.1. https://arxiv.org/pdf/1605.08294

import Definitions.hex_43.hex_83.Def_RRV16_Interaction

namespace RRV16

noncomputable section

/-- The predictable sum of conditional relative entropies along a realized prefix.
Taking the nonnegative part leaves each relative entropy unchanged. -/
def stoppedCompensator {Y : Type} (G : PureGame Y) (b : Bool) (h : List Y) : ℝ :=
  ((List.range h.length).map (fun i =>
    let t := h.take i
    max 0 (∑' y, ((G.law b t) y).toReal *
      Real.log (((G.law b t) y).toReal / ((G.law (!b) t) y).toReal)))).sum

/-- Signed privacy loss of the observed transcript with its predictable drift removed. -/
def centeredLoss {S Y : Type} (p q : PMF (S × List Y)) (G : S → PureGame Y)
    (b : Bool) (v : S × List Y) : ℝ :=
  Real.log ((p v).toReal / (q v).toReal) - stoppedCompensator (G v.1) b v.2

end
end RRV16


