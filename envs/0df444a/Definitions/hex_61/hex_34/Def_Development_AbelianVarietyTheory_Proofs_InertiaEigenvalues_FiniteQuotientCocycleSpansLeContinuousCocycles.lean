-- Prove2me | Definitions.hex_61.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientCocycleSpansLeContinuousCocycles
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientCocycleSpansLeContinuousCocycles
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:36:35.12808+00:00
-- url     : https://prove2.me/theorems/613420c2-d365-5a7c-a3e3-b9bc7febf5ee
-- title:
--   Finite Quotient Cocycle Spans Le Continuous Cocycles
-- statement:
--   Definitions and structural lemmas for Finite Quotient Cocycle Spans Le Continuous Cocycles, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteQuotientCocycleSpansLeContinuousCocycles.lean

import Mathlib
import Definitions.hex_17.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LenCob
import Definitions.hex_85.hex_83.Def_Formalism_SharpRestriction_LevelLetterCocycles_IdempotentChoiceDepthZero
import Definitions.hex_5b.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientCocycleSpanRhoCharLeCocycles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
namespace GlobalTheory.Cut.CocN
open GlobalTheory.Cut.Coc
variable {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (S : IdempotentChoiceData D.nd i)
end GlobalTheory.Cut.CocN
end


