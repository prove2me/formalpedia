-- Prove2me | Definitions.hex_5e.hex_7d.Def_Common_Corollaries_ConductorCount_KodairaSymbol
-- name    : Common_Corollaries_ConductorCount_KodairaSymbol
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:23.98495+00:00
-- url     : https://prove2.me/theorems/5e7df4ca-45ac-5c81-8054-eea4714b2ef2
-- title:
--   Kodaira symbol types
-- statement:
--   An inductive type listing Kodaira symbols: $I_n$, II, III, IV, $I_n^*$, $IV^*$, $III^*$ and $II^*$.
-- source:
--   alpo.ge/statements_only, SzpiroConjectureSharp.lean:136 (identical copy shared by SzpiroConjecture.lean, SzpiroConjectureSharp.lean)

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
namespace Corollaries.ConductorCount
open WeierstrassCurve

inductive KodairaSymbol where
  | typeI (n : ℕ)
  | typeII
  | typeIII
  | typeIV
  | typeIStar (n : ℕ)
  | typeIVStar
  | typeIIIStar
  | typeIIStar


