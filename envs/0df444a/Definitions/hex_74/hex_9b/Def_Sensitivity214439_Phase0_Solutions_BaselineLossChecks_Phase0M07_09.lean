-- Prove2me | Definitions.hex_74.hex_9b.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M07_09
-- name    : Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M07_09
-- status  : Definition
-- author  : @yousofy
-- created : 2026-11-24T13:04:39.131998+00:00
-- url     : https://prove2.me/theorems/749b572c-10e9-47a1-a9d5-59d8da27da84
-- title:
--   Integer dual table for unary loss at ranks $(7,9)$
-- statement:
--   For the unary Paley recipe and rank pair $(i,j)=(7,9)$, this bundle defines the fixed total lookup table
--
--   $$D_{7,9}:\mathbb{N}\longrightarrow\mathbb{N}\times\mathbb{Z}^5.$$
--
--   An entry consists of a denominator and five integer weights for socket multiplicity, guard checks, weak failures, strong failures, and the extra branch constraint. A local state with own heights $a,b$, failure counts $f_i,f_j$, and branch $b_0$ selects its entry using
--
--   $$\kappa(a,b,f_i,f_j,b_0)=2\bigl(8(8(12a+b)+f_i)+f_j\bigr)+b_0.$$
--
--   The table records the exact integer data for the baseline-loss certificate. Companion validity lemmas check the required signs, column domination, and total-cost inequality at every admissible state.
-- source:
--   Formalization for https://prove2.me/campaigns/block-sensitivity-vs-sensitivity; task source lean/Solutions/BaselineLossChecks/Phase0M07_09.lean lines 8–42; SHA256 b3362b1ed14165730fea44b2e49d1ca49b61fd13d2f730f4dd576e771fc81b5d; original campaign checkpoint SHA256 ed463039fb45e15e0e62a99e149dc811ac44ae8f790a5ae03ea5a7501f0639df.

import Definitions.hex_96.hex_bd.Def_Sensitivity214439_Phase0_Solutions_BaselineLossNumeric
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Range

namespace SensitivityBaselineLossNumeric
end SensitivityBaselineLossNumeric



namespace SensitivityBaselineLossNumeric
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false

def phase0_mdual_7_9 (key : ℕ) : Dual :=
  if key < 18304 then
    if key < 16643 then
      if key < 16641 then
        if key = 16640 then ⟨1,78156215775740827794926531246432453211979776,0,0,0,0⟩ else ⟨1,0,0,0,0,0⟩
      else
        if key < 16642 then
          if key = 16641 then ⟨1,78156215775740827794926531246432453211979776,0,0,0,0⟩ else ⟨1,0,0,0,0,0⟩
        else
          if key = 16642 then ⟨1,78156215775740827794926531246432453211979776,0,0,0,0⟩ else ⟨1,0,0,0,0,0⟩
    else
      if key < 16658 then
        if key = 16643 then ⟨1,78156215775740827794926531246432453211979776,0,0,0,0⟩ else ⟨1,0,0,0,0,0⟩
      else
        if key < 16659 then
          if key = 16658 then ⟨1,78156215775740827794926531246432453211979776,0,-231991847509903560173303034021715992692136083456,0,0⟩ else ⟨1,0,0,0,0,0⟩
        else
          if key = 16659 then ⟨1,78156215775740827794926531246432453211979776,0,-231991847509903560173303034021715992692136083456,0,0⟩ else ⟨1,0,0,0,0,0⟩
  else
    if key < 18307 then
      if key < 18305 then
        if key = 18304 then ⟨1,78156215775740827794926531246432453211979776,0,0,0,0⟩ else ⟨1,0,0,0,0,0⟩
      else
        if key < 18306 then
          if key = 18305 then ⟨1,78156215775740827794926531246432453211979776,0,0,0,0⟩ else ⟨1,0,0,0,0,0⟩
        else
          if key = 18306 then ⟨1,78156215775740827794926531246432453211979776,0,0,0,0⟩ else ⟨1,0,0,0,0,0⟩
    else
      if key < 18322 then
        if key = 18307 then ⟨1,78156215775740827794926531246432453211979776,0,0,0,0⟩ else ⟨1,0,0,0,0,0⟩
      else
        if key < 18323 then
          if key = 18322 then ⟨1,78156215775740827794926531246432453211979776,0,-40818381237410729422236519149063395014913032192,0,0⟩ else ⟨1,0,0,0,0,0⟩
        else
          if key = 18323 then ⟨1,78156215775740827794926531246432453211979776,0,-40818381237410729422236519149063395014913032192,0,0⟩ else ⟨1,0,0,0,0,0⟩





end SensitivityBaselineLossNumeric


