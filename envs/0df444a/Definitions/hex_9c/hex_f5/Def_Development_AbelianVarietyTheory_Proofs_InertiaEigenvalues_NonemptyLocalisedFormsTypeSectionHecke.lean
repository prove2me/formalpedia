-- Prove2me | Definitions.hex_9c.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyLocalisedFormsTypeSectionHecke
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyLocalisedFormsTypeSectionHecke
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T23:23:52.689814+00:00
-- url     : https://prove2.me/theorems/9cf53654-8d75-592d-9c5e-9153cd154cac
-- title:
--   Nonempty Localised Forms Type Section Hecke
-- statement:
--   Definitions and structural lemmas for Nonempty Localised Forms Type Section Hecke, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyLocalisedFormsTypeSectionHecke.lean

import Mathlib
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_74.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypeSpaceProjectionToPointEigenspaces
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.L2 NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial GlobalTheory.Pass GlobalTheory.PendOf
noncomputable section
namespace GlobalTheory.PendOf.SecProof
open GlobalTheory.EtaJoin.TypeTieProof Formalism.L2.NG Formalism.AUTREP ReciprocityTheory.Aut
def ioC {D : D7} (i : D.nd.Loc) : FractionRing (D.nd.O i) →+* ℂ := (D.naut.iotaQC i).toRingHom.comp (D.naut.iotaQ i)
end GlobalTheory.PendOf.SecProof
namespace GlobalTheory.PendOf.SecProof
open GlobalTheory.EtaJoin.TypeTieProof Formalism.L2.NG Formalism.AUTREP ReciprocityTheory.Aut
end GlobalTheory.PendOf.SecProof


