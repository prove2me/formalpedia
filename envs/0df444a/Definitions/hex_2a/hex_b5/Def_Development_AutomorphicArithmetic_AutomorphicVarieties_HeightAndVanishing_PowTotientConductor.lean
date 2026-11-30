-- Prove2me | Definitions.hex_2a.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_PowTotientConductor
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_PowTotientConductor
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T14:03:02.175311+00:00
-- url     : https://prove2.me/theorems/2ab59e32-1706-5f69-bef5-9faf2dbcbab0
-- title:
--   Pow Totient Conductor
-- statement:
--   Definitions and structural lemmas for Pow Totient Conductor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/PowTotientConductor.lean

import Definitions.hex_0c.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_LayerLe
import Definitions.hex_02.hex_e5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_HostComp
import Definitions.hex_29.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CmDatumCharTwoAdicOrderBounds
import Definitions.hex_2b.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CompCond
import Definitions.hex_51.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CompAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.Top UpperTheory.V.HV


