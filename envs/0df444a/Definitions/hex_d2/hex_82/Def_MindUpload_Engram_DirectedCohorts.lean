-- Prove2me | Definitions.hex_d2.hex_82.Def_MindUpload_Engram_DirectedCohorts
-- name    : MindUpload_Engram_DirectedCohorts
-- status  : Definition
-- author  : @Secousses
-- created : 2026-12-09T01:35:46.848109+00:00
-- url     : https://prove2.me/theorems/d282c0a2-85eb-5829-a099-778bb2c962be
-- title:
--   Directed cohorts and greedy budget drop
-- statement:
--   A directed cohort records leader and trailer population sizes, their recalls, and caps on removals and additions. $lead$ says the trailer share strictly exceeds the leader share after removals and additions. $budgetDrop$ is the largest weighted loss a budget can force under the caps, allocating greedily to the heavier side. $robustTest$ says the lead survives every such allocation.
-- source:
--   Prove2Me theorem MindUpload.Engram.recallReversalRobust_iff (6f77e6dd-3bf2-572a-b015-c15380c5794e), preamble definitions

import Mathlib.Data.Nat.Basic

namespace MindUpload.Engram

def budgetDrop (budget capA capB weightA weightB : ℕ) : ℕ :=
  if weightB ≤ weightA
    then weightA * min capA budget + weightB * min capB (budget - min capA budget)
    else weightB * min capB budget + weightA * min capA (budget - min capB budget)

structure DirectedCohorts where
  nLeader : ℕ
  nTrailer : ℕ
  leaderRecall : ℕ
  trailerRecall : ℕ
  leaderCap : ℕ
  trailerCap : ℕ
  leaderNonempty : 0 < nLeader
  trailerNonempty : 0 < nTrailer
  leaderRecallValid : leaderRecall ≤ nLeader
  trailerRecallValid : trailerRecall ≤ nTrailer
  leaderCapValid : leaderCap ≤ leaderRecall
  trailerCapValid : trailerCap ≤ nTrailer - trailerRecall

def DirectedCohorts.lead (c : DirectedCohorts) (removed added : ℕ) : Prop :=
  (c.trailerRecall + added) * c.nLeader < (c.leaderRecall - removed) * c.nTrailer

def DirectedCohorts.robustTest (c : DirectedCohorts) (k : ℕ) : Prop :=
  c.trailerRecall * c.nLeader + budgetDrop k c.leaderCap c.trailerCap c.nTrailer c.nLeader
  < c.leaderRecall * c.nTrailer

end MindUpload.Engram


