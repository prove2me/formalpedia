-- Prove2me | Definitions.hex_d5.hex_cd.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SatakeComb
-- name    : Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SatakeComb
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-22T17:14:05.186831+00:00
-- url     : https://prove2.me/theorems/d5cd49b7-855c-4212-ac71-2a0cbdb829d5
-- title:
--   Satake Comb
-- statement:
--   Definitions and structural lemmas for Satake Comb, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SatakeDualWeyl/AdelicIwasawaHecke/SatakeComb.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.UG.P
open Finset
def satakeInv {α : Type} [LinearOrder α] (s S : Finset α) : ℕ :=
  ∑ a ∈ S, ((s \ S).filter (fun l => a < l)).card
end Formalism.UG.P


