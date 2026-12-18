-- Prove2me | Definitions.hex_03.hex_d2.Def_LaborFisherCE_Algorithm1Invariant
-- name    : LaborFisherCE_Algorithm1Invariant
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-17T21:19:08.39573+00:00
-- url     : https://prove2.me/theorems/03d28e6f-0eab-57e8-b62d-8c879391511a
-- title:
--   Flow and surplus invariants of Algorithm 1
-- statement:
--   At a state with prices $p$, spending $b$, and earnings $e$, prices are positive and nonnegative flows exhaust individual endowments on optimal edges. During an active iteration let $S$ be the selected large-surplus set and $\bar\Delta$ its starting surplus. Its components sum to zero. For tasks inside the set,
--   $$0<\bar\Delta_\ell,\qquad \lambda\bar\Delta_\ell<\Delta_\ell\le\bar\Delta_\ell,$$
--   and outside the set the surplus can only increase from its starting value. Upon leaving the spending or earning loop, the corresponding crossing move is unavailable until the prices change. These conditions record the hypotheses needed to analyze price events and the decrease of the potential.
-- source:
--   Chaudhury et al., arXiv:2606.15060v1, Algorithm 1 pp. 12–13, Lemma 2 and Claim 3 p. 13. https://arxiv.org/pdf/2606.15060v1

import Definitions.hex_e7.hex_1d.Def_LaborFisherCE_Algorithm1

namespace LaborFisherCE
open Finset

structure Corridor {k} (S : Finset (Fin k)) (bar d : Fin k → ℝ) (lam : ℝ) : Prop where
  sum_zero : ∑ l, bar l = 0
  large : IsLargeSurplusSet k bar S
  nonempty : S.Nonempty
  pos : ∀ l ∈ S, 0 < bar l
  lower : ∀ l ∈ S, lam * bar l < d l
  upper : ∀ l ∈ S, d l ≤ bar l
  outside : ∀ l ∉ S, bar l ≤ d l

structure AlgorithmInvariant {n m k} (M : LinearMarket n m k) (lam : ℝ) (s : AlgState n m k) : Prop where
  pp : ∀ t, 0 < s.p t
  bn : ∀ i l, 0 ≤ s.b i l
  en : ∀ j l, 0 ≤ s.e j l
  br : ∀ i, ∑ l, s.b i l = M.B i
  er : ∀ j, ∑ l, s.e j l = M.E j
  bs : ∀ i l, 0 < s.b i l → IsMBB M.v s.p i l
  es : ∀ j l, 0 < s.e j l → IsMPB M.c s.p l j
  corr : s.phase ≠ Phase.check → s.phase ≠ Phase.done → Corridor s.S s.Δbar (surplus s.b s.e) lam
  noSpend : s.phase = Phase.earn ∨ s.phase = Phase.price → ¬ ∃ i l r, SpendMoveAvail M s i l r
  noEarn : s.phase = Phase.price → ¬ ∃ j l r, EarnMoveAvail M s j l r


end LaborFisherCE


