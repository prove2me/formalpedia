-- Prove2me | Definitions.hex_6e.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_PZeroLe
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_PZeroLe
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T13:16:22.738081+00:00
-- url     : https://prove2.me/theorems/6e63113a-9bed-55e8-b81c-d09a5c5497c2
-- title:
--   PZero Le
-- statement:
--   Definitions and structural lemmas for PZero Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/PZeroLe.lean

import Mathlib.NumberTheory.Bertrand
import Definitions.hex_0c.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_LayerLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.Top UpperTheory.V.HV


