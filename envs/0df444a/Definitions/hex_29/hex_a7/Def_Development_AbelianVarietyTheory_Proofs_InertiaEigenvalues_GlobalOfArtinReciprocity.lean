-- Prove2me | Definitions.hex_29.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GlobalOfArtinReciprocity
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GlobalOfArtinReciprocity
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:51:09.272811+00:00
-- url     : https://prove2.me/theorems/29a70148-ca0d-58c5-99df-864edd101d91
-- title:
--   Global Of Artin Reciprocity
-- statement:
--   Definitions and structural lemmas for Global Of Artin Reciprocity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GlobalOfArtinReciprocity.lean

import Mathlib
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthQuotEqZeroIff
import Definitions.hex_85.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthsModuloSubmoduleAgreeStatement
import Definitions.hex_7c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CutCongruenceValEqHeckeValueIdealOffSupportValStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass
namespace GlobalTheory.StepGlobalPf
variable {D : D7} (i : D.nd.Loc)
variable (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
end GlobalTheory.StepGlobalPf


