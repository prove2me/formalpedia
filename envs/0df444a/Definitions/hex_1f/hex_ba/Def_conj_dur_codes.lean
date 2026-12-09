-- Prove2me | Definitions.hex_1f.hex_ba.Def_conj_dur_codes
-- name    : conj_dur_codes
-- status  : Definition
-- author  : @Secousses
-- created : 2026-12-09T07:11:17.985843+00:00
-- url     : https://prove2.me/theorems/1fba7ab8-0706-5233-9725-1beda677652c
-- title:
--   Extended Hamming parity-check columns and syndromes
-- statement:
--   Extended Hamming parity-check columns and syndromes — model definitions for the mission 'CONJECTURA hard target: covering radius $2$ of extended Hamming codes'. See the mission description for context.
-- source:
--   CONJECTURA hard-target portfolio; see mission description

import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace ConjDurCodes

/-- Column `j` of the extended Hamming parity-check matrix: binary digits of
    `j + 1` in the first `m` coordinates, `1` in the last coordinate. The final
    column (index `2^m - 1`) is `0` in the first `m` coordinates and `1` in the
    last. -/
def col (m : ℕ) (j : Fin (2 ^ m)) : Fin (m + 1) → ZMod 2 := fun i =>
  if i.val < m then
    if j.val < 2 ^ m - 1 then
      if ((j.val + 1) / 2 ^ i.val) % 2 = 1 then 1 else 0
    else 0
  else 1

def syndrome (m : ℕ) (p : Fin (2 ^ m) → Bool) : Fin (m + 1) → ZMod 2 :=
  Finset.sum Finset.univ (fun j => if p j then col m j else 0)

def weight (m : ℕ) (p : Fin (2 ^ m) → Bool) : ℕ :=
  (Finset.univ.filter (fun j => p j = true)).card
end ConjDurCodes


