-- Prove2me | Definitions.hex_18.hex_f3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ImaginaryGenerator
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ImaginaryGenerator
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T20:20:07.011775+00:00
-- url     : https://prove2.me/theorems/18f366f2-d1b3-5748-b1ef-a7a6cc4b0cdb
-- title:
--   Imaginary Generator
-- statement:
--   Definitions and structural lemmas for Imaginary Generator, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ImaginaryGenerator.lean

import Definitions.hex_d5.hex_2e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RealTransport_RealTransport
import Definitions.hex_6f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AlmostNormFinDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Published
open UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.Bc


