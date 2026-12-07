-- Prove2me | Definitions.hex_36.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CountI
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CountI
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:08:53.573402+00:00
-- url     : https://prove2.me/theorems/3670e41f-256e-5591-92ed-c0b1601ddc6c
-- title:
--   Count I
-- statement:
--   Definitions and structural lemmas for Count I, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/CountI.lean

import Definitions.hex_0c.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_LayerLe
import Definitions.hex_03.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_GdOfHost
import Definitions.hex_aa.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_OrbFacts
import Definitions.hex_79.hex_da.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_OrbSum
import Definitions.hex_ea.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_SplittingFieldIsoQuadratic
import Definitions.hex_1e.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_HostIndex
import Definitions.hex_80.hex_2e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_primesex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.Top UpperTheory.V.HV


