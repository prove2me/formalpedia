-- Prove2me | solution 1 for Hodge1Core.bipyramid_odd_base_chain
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:22:20.176261+00:00
-- url     : https://prove2.me/submissions/f1c9bd47-d9e0-4d5f-8644-e96463066c62

import Definitions.hex_00.hex_62.Def_Hodge1LaplacianSNFCore_95RVFB

open Hodge1Core

theorem solution (k : Nat) :
    pellQ k ∣ 2 * pellQ k :=
  Nat.dvd_mul_left (pellQ k) 2
