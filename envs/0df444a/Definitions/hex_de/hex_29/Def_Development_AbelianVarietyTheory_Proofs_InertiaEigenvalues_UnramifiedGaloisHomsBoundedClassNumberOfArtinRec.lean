-- Prove2me | Definitions.hex_de.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedGaloisHomsBoundedClassNumberOfArtinRec
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedGaloisHomsBoundedClassNumberOfArtinRec
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T19:04:47.535318+00:00
-- url     : https://prove2.me/theorems/de292a94-0b45-5ef5-a468-69b1abe76ff9
-- title:
--   Unramified Galois Homs Bounded Class Number Of Artin Rec
-- statement:
--   Definitions and structural lemmas for Unramified Galois Homs Bounded Class Number Of Artin Rec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnramifiedGaloisHomsBoundedClassNumberOfArtinRec.lean

import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_25.hex_47.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_Statement
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_5b.hex_f8.Def_ReciprocityTheory_NeutralLocalFields_HilbertClassField
import Definitions.hex_9d.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HilbertClassFieldOfGlobalArtinReciprocityStatement
import Definitions.hex_c9.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthAddMonoidHomFiniteGroupFractionQuotientLeStatement
import Definitions.hex_d5.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HilbertSubgroupLeKerOfKillsInertiaStatement
import Definitions.hex_2d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisAddHomVanishesComplexConjugationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
namespace GlobalTheory.UnramifiedClassBound
open Neutral.HilbertClassField
end GlobalTheory.UnramifiedClassBound


