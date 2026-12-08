-- Prove2me | Definitions.hex_46.hex_98.Def_Common_OptimalSubvarieties_exponentialCharacter
-- name    : Common_OptimalSubvarieties_exponentialCharacter
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:47:53.168323+00:00
-- url     : https://prove2.me/theorems/46987bdb-986a-5c8c-8cfa-f42118638e35
-- title:
--   Exponential character
-- statement:
--   The map sending $t$ to $e^{2\pi i t}$.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:155 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

import Mathlib
import Definitions.hex_b9.hex_fc.Def_Common_PureShimura_periodPoints

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace Common
namespace OptimalSubvarieties
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def exponentialCharacter (t : ℂ) : ℂ := exp (2 * Real.pi * I * t)


