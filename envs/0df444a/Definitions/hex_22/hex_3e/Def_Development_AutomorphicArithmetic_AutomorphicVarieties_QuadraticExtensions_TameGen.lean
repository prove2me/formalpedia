-- Prove2me | Definitions.hex_22.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_TameGen
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_TameGen
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T13:24:45.789519+00:00
-- url     : https://prove2.me/theorems/223edb8e-d164-55d4-b1af-19dd5dbbb0d4
-- title:
--   Tame Gen
-- statement:
--   Definitions and structural lemmas for Tame Gen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/QuadraticExtensions/TameGen.lean

import Definitions.hex_bc.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_ModulusAdjoinISqrtNegPrimes
import Definitions.hex_01.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuationApplyOfWild
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Two
open scoped Pointwise


