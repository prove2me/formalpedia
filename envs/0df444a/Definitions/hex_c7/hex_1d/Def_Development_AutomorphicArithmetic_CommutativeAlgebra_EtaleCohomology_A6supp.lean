-- Prove2me | Definitions.hex_c7.hex_1d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_A6supp
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_A6supp
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T19:30:50.534778+00:00
-- url     : https://prove2.me/theorems/c71d48a6-297f-57dc-9cc1-07a404bd5249
-- title:
--   A6supp
-- statement:
--   Definitions and structural lemmas for A6supp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/A6supp.lean

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace UpperTheory.Et
open GlobalTheory.EtC
structure Base : Prop where
  a1 : GlobalTheory.EtC.A1
  a2 : GlobalTheory.EtC.A2
  a3 : GlobalTheory.EtC.A3
  a4 : GlobalTheory.EtC.A4
  a5 : GlobalTheory.EtC.A5
  a6nat : GlobalTheory.EtC.DivisorNaturality
  a6ring : GlobalTheory.EtC.DivisorRingCompatibility
  a6supp : GlobalTheory.EtC.DivisorSupportCondition
  a6add : GlobalTheory.EtC.DivisorAdditivity
  a7 : GlobalTheory.EtC.A7
  a8 : GlobalTheory.EtC.A8
  a9 : GlobalTheory.EtC.A9
  a10 : GlobalTheory.EtC.A10
  a11 : GlobalTheory.EtC.A11
  b1 : GlobalTheory.EtC.B1
  b2 : GlobalTheory.EtC.B2
  b3 : GlobalTheory.EtC.B3
  b4 : GlobalTheory.EtC.B4
  b5 : GlobalTheory.EtC.B5
  b6pic : GlobalTheory.EtC.DivisorPicardCompatibility
  b6h1 : GlobalTheory.EtC.B6h1
  b7 : GlobalTheory.EtC.B7
  c1 : GlobalTheory.EtC.C1
  c2 : GlobalTheory.EtC.C2
  c3 : GlobalTheory.EtC.C3
  c4 : GlobalTheory.EtC.C4
  c5 : GlobalTheory.EtC.C5
  d1 : GlobalTheory.EtC.D1
  d2 : GlobalTheory.EtC.D2
  d3 : GlobalTheory.EtC.D3
  e1 : GlobalTheory.EtC.E1
  e2 : GlobalTheory.EtC.E2
  e3 : GlobalTheory.EtC.E3
  e4 : GlobalTheory.EtC.E4
  e6 : GlobalTheory.EtC.E6
  e8 : GlobalTheory.EtC.E8
end UpperTheory.Et


