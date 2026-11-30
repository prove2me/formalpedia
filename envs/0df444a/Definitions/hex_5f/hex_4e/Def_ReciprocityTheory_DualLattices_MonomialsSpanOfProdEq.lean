-- Prove2me | Definitions.hex_5f.hex_4e.Def_ReciprocityTheory_DualLattices_MonomialsSpanOfProdEq
-- name    : ReciprocityTheory_DualLattices_MonomialsSpanOfProdEq
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-25T16:46:26.1965+00:00
-- url     : https://prove2.me/theorems/5f4e4dbc-7739-4bd1-9c31-e7cc6267abe8
-- title:
--   Monomials Span Of Prod Eq
-- statement:
--   Definitions and structural lemmas for Monomials Span Of Prod Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/MonomialsSpanOfProdEq.lean

import Definitions.hex_c1.hex_55.Def_ReciprocityTheory_DualLattices_EigenLiftsFrobeniusStatement
import Definitions.hex_0f.hex_b9.Def_ReciprocityTheory_DualLattices_PowMemCarrier
import Definitions.hex_51.hex_8b.Def_ReciprocityTheory_DualLattices_SumValCoord
import Definitions.hex_d8.hex_1a.Def_ReciprocityTheory_DualLattices_MemAugIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
namespace ReciprocityTheory.PGsh.Up
open ReciprocityTheory.PGsh.L2
section Basis
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
end Basis
end ReciprocityTheory.PGsh.Up


