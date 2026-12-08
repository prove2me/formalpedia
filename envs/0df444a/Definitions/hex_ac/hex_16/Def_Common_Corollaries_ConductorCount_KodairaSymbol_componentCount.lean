-- Prove2me | Definitions.hex_ac.hex_16.Def_Common_Corollaries_ConductorCount_KodairaSymbol_componentCount
-- name    : Common_Corollaries_ConductorCount_KodairaSymbol_componentCount
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:05.892508+00:00
-- url     : https://prove2.me/theorems/ac16fe35-89ba-5f2a-9b0d-2dd29f8539e1
-- title:
--   Component count of a Kodaira symbol
-- statement:
--   The number of components assigned to each Kodaira symbol, such as $\max(n,1)$ for $I_n$ and $n+5$ for $I_n^*$.
-- source:
--   alpo.ge/statements_only, SzpiroConjectureSharp.lean:146 (identical copy shared by SzpiroConjecture.lean, SzpiroConjectureSharp.lean)

import Mathlib
import Definitions.hex_5e.hex_7d.Def_Common_Corollaries_ConductorCount_KodairaSymbol

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
namespace Corollaries.ConductorCount
open WeierstrassCurve

def KodairaSymbol.componentCount : KodairaSymbol → ℕ
  | typeI n => max n 1
  | typeII => 1
  | typeIII => 2
  | typeIV => 3
  | typeIStar n => n + 5
  | typeIVStar => 7
  | typeIIIStar => 8
  | typeIIStar => 9


