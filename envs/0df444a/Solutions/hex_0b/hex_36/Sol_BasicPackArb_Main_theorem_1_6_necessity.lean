-- Prove2me | solution 1 for BasicPackArb.Main.theorem_1_6_necessity
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:44:00.117188+00:00
-- url     : https://prove2.me/submissions/89689485-1fe8-4e13-86f1-00228f3a1958

import Theorems.hex_46.hex_e5.Thm_BasicPackArb_Main_theorem_1_6

open BasicPackArb.Main

theorem solution {V Arc S : Type*} [Fintype V] [DecidableEq V] [Fintype S]
    (D : Digraph V Arc) (π : S → V) (M : Matroid S) (hM : M.E = Set.univ)
    (hT : ∃ T : S → Arborescence D, IsBasicPacking D π M T) :
    MIndependent π M ∧ MConnected D π M  := by
  exact (theorem_1_6 D π M hM).mp hT
