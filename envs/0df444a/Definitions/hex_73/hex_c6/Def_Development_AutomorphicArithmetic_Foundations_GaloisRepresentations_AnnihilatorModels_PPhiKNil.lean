-- Prove2me | Definitions.hex_73.hex_c6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_PPhiKNil
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_PPhiKNil
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T15:29:03.888075+00:00
-- url     : https://prove2.me/theorems/73c61975-ad7c-5574-9f43-9983dab81f3f
-- title:
--   PPhi KNil
-- statement:
--   Definitions and structural lemmas for PPhi KNil, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/PPhiKNil.lean

import Mathlib
import Definitions.hex_a1.hex_e4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_PhiKOfNil
import Definitions.hex_57.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_GenericScale
import Definitions.hex_54.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSstAtOfIsCrysAt
import Definitions.hex_65.hex_90.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPstAtOfIsSstAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.GalOfCusp TensorProduct Module
open UpperTheory.Gal.crystallineComparison


