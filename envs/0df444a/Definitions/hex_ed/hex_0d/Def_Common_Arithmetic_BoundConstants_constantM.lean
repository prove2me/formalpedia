-- Prove2me | Definitions.hex_ed.hex_0d.Def_Common_Arithmetic_BoundConstants_constantM
-- name    : Common_Arithmetic_BoundConstants_constantM
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:14.159506+00:00
-- url     : https://prove2.me/theorems/ed0df3f1-da9d-5e25-be09-ef93074b4e81
-- title:
--   Constant M from D and P
-- statement:
--   Given functions $D$ and $P$, returns $P(2k\,D(20k^4))$.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:343 (identical copy shared by EffectiveFaltingsCosets.lean, FueterPolyaConjecture.lean)

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
namespace Arithmetic.BoundConstants

def constantM (D P : ℕ → ℕ) (k : ℕ) : ℕ := P (2 * k * D (20 * k ^ 4))


