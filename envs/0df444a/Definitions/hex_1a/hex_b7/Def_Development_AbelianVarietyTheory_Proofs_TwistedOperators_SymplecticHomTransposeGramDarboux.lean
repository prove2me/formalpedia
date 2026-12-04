-- Prove2me | Definitions.hex_1a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymplecticHomTransposeGramDarboux
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymplecticHomTransposeGramDarboux
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T16:43:02.136433+00:00
-- url     : https://prove2.me/theorems/1ab7d5b5-0f14-5bef-8d71-6b8350d7f85e
-- title:
--   Symplectic Hom Transpose Gram Darboux
-- statement:
--   Definitions and structural lemmas for Symplectic Hom Transpose Gram Darboux, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SymplecticHomTransposeGramDarboux.lean

import Mathlib
import Definitions.hex_a9.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsReading
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.DarbouxSymp
variable {D : D7}
end GlobalTheory.DarbouxSymp


