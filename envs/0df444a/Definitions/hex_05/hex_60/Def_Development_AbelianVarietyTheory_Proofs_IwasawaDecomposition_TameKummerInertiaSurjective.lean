-- Prove2me | Definitions.hex_05.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameKummerInertiaSurjective
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameKummerInertiaSurjective
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T01:22:04.711791+00:00
-- url     : https://prove2.me/theorems/0560986c-181f-57f8-97e6-c01365c9abda
-- title:
--   Tame Kummer Inertia Surjective
-- statement:
--   Definitions and structural lemmas for Tame Kummer Inertia Surjective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TameKummerInertiaSurjective.lean

import Mathlib
import Definitions.hex_51.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EmbeddingMemCoefficientField
import Definitions.hex_af.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValSubOneLtOfRed
import Definitions.hex_e8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteGaloisInertiaLiftsAbsoluteInertiaRat
import Definitions.hex_1a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompositumIntermediateFieldExistsPlaceValuationE
import Definitions.hex_f6.hex_db.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsInertiaLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.FrobeniusOrbits Formalism.L2.Host Formalism.L2.NT Formalism.L2.TwC Formalism.L2.NC NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting
noncomputable section
namespace GlobalTheory.TameKummerInertia
end GlobalTheory.TameKummerInertia


