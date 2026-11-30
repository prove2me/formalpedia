-- Prove2me | Definitions.hex_d9.hex_08.Def_Formalism_LocalRingCardinality_DataMink
-- name    : Formalism_LocalRingCardinality_DataMink
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T13:17:11.158308+00:00
-- url     : https://prove2.me/theorems/d90875cd-4584-5b3b-afca-5b7c2b79252c
-- title:
--   Data Mink
-- statement:
--   Definitions and structural lemmas for Data Mink, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataMink.lean

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_bf.hex_8b.Def_Formalism_FlagUnipotentLattices_MemOfOrthogonalAnisotropic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.BasicNotions
abbrev minkM (n : ℕ) : ℕ := Formalism.HermitianLatticeCounting.S6.minkowskiM n
def DGamMink (D : D7) : Prop := (D.mem D.u₀).C.DGam = minkM (2 * D.R.f * D.R.N D.R.m)
end Formalism.BasicNotions


