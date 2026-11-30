-- Prove2me | Definitions.hex_1e.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_HostIndex
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_HostIndex
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T13:17:00.819392+00:00
-- url     : https://prove2.me/theorems/1ec6290f-12a8-4450-840d-f7743bd7d1d6
-- title:
--   Host Index
-- statement:
--   Definitions and structural lemmas for Host Index, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/HostIndex.lean

import Definitions.hex_0c.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_LayerLe
import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.Top UpperTheory.V.HV


