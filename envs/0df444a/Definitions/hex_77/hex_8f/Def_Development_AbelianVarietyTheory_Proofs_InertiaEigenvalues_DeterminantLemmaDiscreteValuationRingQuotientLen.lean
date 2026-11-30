-- Prove2me | Definitions.hex_77.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeterminantLemmaDiscreteValuationRingQuotientLen
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeterminantLemmaDiscreteValuationRingQuotientLen
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T04:59:33.824748+00:00
-- url     : https://prove2.me/theorems/778f1363-6d1e-401b-a4a7-f5485bed6f89
-- title:
--   Determinant Lemma Discrete Valuation Ring Quotient Len
-- statement:
--   Definitions and structural lemmas for Determinant Lemma Discrete Valuation Ring Quotient Len, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DeterminantLemmaDiscreteValuationRingQuotientLen.lean

import Mathlib
import Definitions.hex_6e.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GlobalCore
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
open IsDiscreteValuationRing
namespace GlobalTheory.DetGen
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
end GlobalTheory.DetGen


