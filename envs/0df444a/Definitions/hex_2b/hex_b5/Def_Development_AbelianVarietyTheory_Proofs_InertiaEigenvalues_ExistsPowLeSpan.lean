-- Prove2me | Definitions.hex_2b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowLeSpan
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowLeSpan
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T06:50:07.881254+00:00
-- url     : https://prove2.me/theorems/2bb579b3-fb88-49a5-84a4-ce7b56ee331f
-- title:
--   Exists Pow Le Span
-- statement:
--   Definitions and structural lemmas for Exists Pow Le Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPowLeSpan.lean

import Mathlib
import Definitions.hex_0a.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BlockComplementLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.BlockRepresentationsSemisimple Formalism.BasicNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual
namespace GlobalTheory.CoeffEmbedding
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N) (i : N.Loc)
end GlobalTheory.CoeffEmbedding


