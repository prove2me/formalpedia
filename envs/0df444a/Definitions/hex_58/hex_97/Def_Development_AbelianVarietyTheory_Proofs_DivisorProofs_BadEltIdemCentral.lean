-- Prove2me | Definitions.hex_58.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BadEltIdemCentral
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BadEltIdemCentral
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T04:12:37.539898+00:00
-- url     : https://prove2.me/theorems/5897cdda-85f9-5a6a-9275-f09a8fdc1f20
-- title:
--   Bad Elt Idem Central
-- statement:
--   Definitions and structural lemmas for Bad Elt Idem Central, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BadEltIdemCentral.lean

import Mathlib
import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_5d.hex_bf.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders GlobalTheory.BadCount Module
namespace GlobalTheory.BadCount.IdemCen
variable (D : D7)
local instance neZeroTypePrime (k : Fin 2) : NeZero (D.host.g k) := ⟨(D.host.g_prime k).ne_zero⟩
def fac (k : Fin 2) (t : Tup D k) (kv : Σ k : Fin 2, D.nd.PlG k) :
    MonoidAlgebra ℂ (GL (Fin D.R.r) (ZMod (D.host.g kv.1))) :=
  if h : kv.1 = k then h.symm ▸ D.ntypes.eSer k (t (h ▸ kv.2)) else 1
variable {D}
end GlobalTheory.BadCount.IdemCen


