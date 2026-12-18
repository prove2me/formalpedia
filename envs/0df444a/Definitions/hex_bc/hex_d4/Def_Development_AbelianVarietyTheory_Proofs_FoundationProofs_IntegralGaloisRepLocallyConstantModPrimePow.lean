-- Prove2me | Definitions.hex_bc.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralGaloisRepLocallyConstantModPrimePow
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralGaloisRepLocallyConstantModPrimePow
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T12:15:34.100451+00:00
-- url     : https://prove2.me/theorems/bcd4cef1-2194-5234-99af-cfe7f57d6733
-- title:
--   Integral Galois Rep Locally Constant Mod Prime Pow
-- statement:
--   Definitions and structural lemmas for Integral Galois Rep Locally Constant Mod Prime Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegralGaloisRepLocallyConstantModPrimePow.lean

import Mathlib
import Definitions.hex_12.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResPlaneSmulEqZero
import Definitions.hex_d4.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormLePowIffDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix


