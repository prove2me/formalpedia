-- Prove2me | Definitions.hex_91.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoupledTameInertiaGenerator
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoupledTameInertiaGenerator
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T02:08:18.332476+00:00
-- url     : https://prove2.me/theorems/91eb074b-8808-5163-a1c0-6327e1445ba8
-- title:
--   Exists Coupled Tame Inertia Generator
-- statement:
--   Definitions and structural lemmas for Exists Coupled Tame Inertia Generator, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCoupledTameInertiaGenerator.lean

import Mathlib
import Definitions.hex_af.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValSubOneLtOfRed
import Definitions.hex_ec.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueFieldOverPlaceAlgClosureStatement
import Definitions.hex_76.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRootOfUnityLiftFromResidueFieldStatement
import Definitions.hex_19.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameKummerInertiaSurjectiveStatement
import Definitions.hex_ed.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertiaWildOfTrivialTameCharactersStatement
import Definitions.hex_51.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EmbeddingMemCoefficientField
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


