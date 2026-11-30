-- Prove2me | Definitions.hex_2e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AmbientTypeConjugatePlaceAtSplitPrime
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AmbientTypeConjugatePlaceAtSplitPrime
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T21:43:47.103861+00:00
-- url     : https://prove2.me/theorems/2e9504ad-c8db-5efe-ab68-add0b4e7d4a4
-- title:
--   Ambient Type Conjugate Place At Split Prime
-- statement:
--   Definitions and structural lemmas for Ambient Type Conjugate Place At Split Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AmbientTypeConjugatePlaceAtSplitPrime.lean

import Mathlib
import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_f2.hex_c2.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SplitPlaceTypes
import Definitions.hex_76.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitRowAt
import Definitions.hex_30.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EmbTypeUeIffLocalEmbeddingInCMHalfTypeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.IndefiniteRowSideFullHecke.SplitPlaceTypes
namespace GlobalTheory.TypeConjSplit
end GlobalTheory.TypeConjSplit


