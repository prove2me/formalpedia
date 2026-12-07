-- Prove2me | solution 2 for Falmagne.Examples.deterministic_forward_choice_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:46:51.050212+00:00
-- url     : https://prove2.me/submissions/25cb37c9-a649-4b3a-919d-9c2f1e22b3d6

module
public import Definitions.hex_5f.hex_ad.Def_EconomicsNextProof_Conservation
public import Definitions.hex_89.hex_55.Def_EconomicsNextProof_Representation
public import Definitions.hex_44.hex_e9.Def_EconomicsNextProof_Falmagne
public import Definitions.hex_ac.hex_36.Def_EconomicsNextProof_Examples
set_option autoImplicit true
@[expose] public section
public section
open Falmagne Falmagne.Examples
open Finset EconomicsNextProof
theorem solution :
    rankingChoice forwardRanking univ (0 : Fin 4) = 1 := by 
  first | rfl | exact map_one _ | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | ring | omega
