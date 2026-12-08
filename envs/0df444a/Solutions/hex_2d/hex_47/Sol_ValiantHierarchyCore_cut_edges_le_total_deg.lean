-- Prove2me | solution 1 for ValiantHierarchyCore.cut_edges_le_total_deg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T16:53:42.499923+00:00
-- url     : https://prove2.me/submissions/8999bf01-5a7e-4d7a-b937-94cd16ea6976

import Definitions.hex_cd.hex_ec.Def_ValiantHierarchyCore_8VAS9J
import Theorems.hex_4c.hex_a5.Thm_ValiantHierarchyCore_sumNat_le

open ValiantHierarchyCore

theorem solution {n : Nat} (Adj : Fin n → Fin n → Bool) (S : Fin n → Bool) :
    sumNat (fun u => sumNat (fun v => cutInd Adj S u v)) ≤
    sumNat (fun u => sumNat (fun v => adjInd Adj u v)) := by
  apply sumNat_le
  intro u
  apply sumNat_le
  intro v
  unfold cutInd adjInd
  cases Adj u v <;> cases S u <;> cases S v <;> decide
