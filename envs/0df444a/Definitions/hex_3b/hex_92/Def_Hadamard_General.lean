-- Prove2me | Definitions.hex_3b.hex_92.Def_Hadamard_General
-- name    : Hadamard_General
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T14:05:20.447233+00:00
-- url     : https://prove2.me/theorems/3b925b7b-adb4-50b6-842a-4301a6c14bed
-- title:
--   General
-- statement:
--   Definitions and structural lemmas for General, from Nicholas Bulka (nicholasbulka/li-criterion-rh-equivalence-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Li's criterion for the Riemann Hypothesis development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/General.lean

import Definitions.hex_d9.hex_c6.Def_Hadamard_General_Factorization
import Theorems.hex_05.hex_24.Thm_Hadamard_General_hadamard_factorization_general

set_option autoImplicit false
namespace Hadamard
export General
  ( canonicalProductZeroSetMultiplicityRank
    canonicalProductZeroSetMultiplicityRank_one
    hadamard_factorization_general )
end Hadamard


