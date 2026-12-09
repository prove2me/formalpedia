-- Prove2me | Definitions.hex_58.hex_78.Def_MindUpload_RecallRebound_History
-- name    : MindUpload_RecallRebound_History
-- status  : Definition
-- author  : @Secousses
-- created : 2026-12-09T21:23:54.385086+00:00
-- url     : https://prove2.me/theorems/5878aee5-ddd5-59e8-993e-af8d40fd70c2
-- title:
--   Recall rebound history counters
-- statement:
--   The same $n$ items are tested for recall at three successive visits, with success or failure recorded each time. A history records, for each of the eight success-or-failure patterns across the three visits, how many items follow that pattern; each count is a nonnegative integer. From a history one reads off the total population, the numbers of successes at the first, middle and last visits, and the pooled switch count across the two gaps, where an item changing in both gaps contributes twice. The helpers $Lo$ and $Hi$ give the lower and upper bounds for the number of items in a two-visit transition cell given its two marginals.\n\nThis definition package is the verbatim preamble of the theorem on exact rebound counts: a rebound is the pattern success, failure, success, and the theorem characterises the possible rebound counts compatible with the three visit totals and the pooled switch count.
-- source:
--   https://mind-upload.com/projects/engram/

import Mathlib.Data.Int.Basic

namespace MindUpload.RecallRebound

structure History where
  n000 : ℤ
  n001 : ℤ
  n010 : ℤ
  n011 : ℤ
  n100 : ℤ
  n101 : ℤ
  n110 : ℤ
  n111 : ℤ

def Valid (h : History) : Prop :=
  0 ≤ h.n000 ∧ 0 ≤ h.n001 ∧ 0 ≤ h.n010 ∧ 0 ≤ h.n011 ∧
  0 ≤ h.n100 ∧ 0 ≤ h.n101 ∧ 0 ≤ h.n110 ∧ 0 ≤ h.n111

def population (h : History) : ℤ :=
  h.n000+h.n001+h.n010+h.n011+h.n100+h.n101+h.n110+h.n111

def first (h : History) : ℤ := h.n100+h.n101+h.n110+h.n111
def middle (h : History) : ℤ := h.n010+h.n011+h.n110+h.n111
def last (h : History) : ℤ := h.n001+h.n011+h.n101+h.n111

def switches (h : History) : ℤ :=
  h.n001+2*h.n010+h.n011+h.n100+2*h.n101+h.n110

def Lo (nMiddle endpoint : ℤ) : ℤ := max 0 (endpoint-nMiddle)
def Hi (n nMiddle endpoint : ℤ) : ℤ := min endpoint (n-nMiddle)

end MindUpload.RecallRebound


