-- Prove2me | solution 1 for ChamberDagSignCore.strict_potential_acyclic
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:51:40.843552+00:00
-- url     : https://prove2.me/submissions/0415bda1-0013-4861-b5df-0370ee3fbb94

import Definitions.hex_59.hex_a2.Def_ChamberDagSignCore_96DTVT
import Theorems.hex_c5.hex_e1.Thm_ChamberDagSignCore_walk_potential_gain

open ChamberDagSignCore

theorem solution {V : Type} (E : V → V → Prop) (Phi : V → Int)
    (hmono : ∀ u v : V, E u v → Phi u < Phi v)
    (k : Nat) (hk : 1 ≤ k) (u : V) : ¬ DirWalk E k u u := by
  intro hcyc
  have hgain := walk_potential_gain E Phi hmono k u u hcyc
  omega
