-- Prove2me | Definitions.hex_af.hex_21.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscriminantNonzeroOfInjectiveTops
-- name    : Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscriminantNonzeroOfInjectiveTops
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:26:56.318128+00:00
-- url     : https://prove2.me/theorems/af213f9f-9b9a-59f7-8620-6da5aa539304
-- title:
--   Discriminant Nonzero Of Injective Tops
-- statement:
--   Definitions and structural lemmas for Discriminant Nonzero Of Injective Tops, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DiscriminantNonzeroOfInjectiveTops.lean

import Definitions.hex_43.hex_9e.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_CoarseLabelFactorisation
import Definitions.hex_c6.hex_1d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FrobeniusReductionProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
namespace Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
def LateVectorsDistinctLeadingTerms : Prop :=
  ∀ (p n' r K : ℕ) [NeZero n'] [NeZero r] [NeZero K] (X : Dat n' r), X.Hyp p K → ∀ j, ∀ x ∈ X.toLate j,
    Function.Injective fun a : Fin r => posOf n' (X.row j x a)
end Formalism.MainNotions.SelectionLemmas.Pf


