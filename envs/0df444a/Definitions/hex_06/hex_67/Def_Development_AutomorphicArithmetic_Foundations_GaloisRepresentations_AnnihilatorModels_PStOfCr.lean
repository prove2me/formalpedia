-- Prove2me | Definitions.hex_06.hex_67.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_PStOfCr
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_PStOfCr
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T22:34:32.92953+00:00
-- url     : https://prove2.me/theorems/06676bd2-ef67-58ca-a7c4-5b9c6e6d3556
-- title:
--   PSt Of Cr
-- statement:
--   Definitions and structural lemmas for PSt Of Cr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/PStOfCr.lean

import Mathlib
import Definitions.hex_57.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_GenericScale
import Definitions.hex_54.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSstAtOfIsCrysAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.GalOfCusp TensorProduct Module
open UpperTheory.Gal.crystallineComparison


