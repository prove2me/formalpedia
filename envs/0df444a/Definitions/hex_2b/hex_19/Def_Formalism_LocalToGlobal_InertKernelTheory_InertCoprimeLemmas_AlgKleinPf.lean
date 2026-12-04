-- Prove2me | Definitions.hex_2b.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKleinPf
-- name    : Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKleinPf
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T14:22:19.521095+00:00
-- url     : https://prove2.me/theorems/2b1982d8-3253-55de-ba2c-5f5dd95dbb4e
-- title:
--   Alg Klein Pf
-- statement:
--   Definitions and structural lemmas for Alg Klein Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AlgKleinPf.lean

import Definitions.hex_e9.hex_79.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKlein
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Classical
open scoped ComplexConjugate Topology
namespace AlgP
section KleinPf
open Formalism.L2.Th1.F
end KleinPf
section KleinAllPf
end KleinAllPf
end AlgP
end Formalism.L2.KerInert


