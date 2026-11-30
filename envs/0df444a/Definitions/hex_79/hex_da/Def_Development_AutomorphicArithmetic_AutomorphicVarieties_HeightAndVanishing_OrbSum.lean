-- Prove2me | Definitions.hex_79.hex_da.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_OrbSum
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_OrbSum
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T13:20:37.392753+00:00
-- url     : https://prove2.me/theorems/79da244b-52df-55ba-bf90-dab5de4930ae
-- title:
--   Orb Sum
-- statement:
--   Definitions and structural lemmas for Orb Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/OrbSum.lean

import Definitions.hex_0c.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_LayerLe
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.Top UpperTheory.V.HV


