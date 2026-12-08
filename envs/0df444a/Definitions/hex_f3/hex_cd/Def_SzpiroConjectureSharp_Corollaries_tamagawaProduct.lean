-- Prove2me | Definitions.hex_f3.hex_cd.Def_SzpiroConjectureSharp_Corollaries_tamagawaProduct
-- name    : SzpiroConjectureSharp_Corollaries_tamagawaProduct
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:53:18.653196+00:00
-- url     : https://prove2.me/theorems/f3cdedb4-b63a-56b3-be14-f04e8df4629b
-- title:
--   Tamagawa product
-- statement:
--   The product over all primes of the local index of an integral Weierstrass curve.
-- source:
--   alpo.ge/statements_only, SzpiroConjectureSharp.lean:229

import Mathlib
import Definitions.hex_7c.hex_df.Def_SzpiroConjectureSharp_Corollaries_ConductorCount_conductor
import Definitions.hex_e8.hex_92.Def_SzpiroConjectureSharp_Corollaries_localIndex

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SzpiroConjectureSharp
namespace Corollaries
open Corollaries.ConductorCount Real WeierstrassCurve CongruenceSubgroup
open scoped Classical

noncomputable def tamagawaProduct (W : WeierstrassCurve ℤ) : ℕ :=
  ∏ᶠ p : Nat.Primes,
    haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
    localIndex (W.baseChange ℤ_[p])


