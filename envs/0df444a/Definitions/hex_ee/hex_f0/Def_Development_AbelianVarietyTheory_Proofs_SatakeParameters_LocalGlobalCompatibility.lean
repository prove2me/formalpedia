-- Prove2me | Definitions.hex_ee.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalGlobalCompatibility
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalGlobalCompatibility
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T23:25:38.894546+00:00
-- url     : https://prove2.me/theorems/eef09b88-514e-5ef3-b61b-b95d4bf6a9ff
-- title:
--   Local Global Compatibility
-- statement:
--   Definitions and structural lemmas for Local Global Compatibility, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalGlobalCompatibility.lean

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_23.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisRepBaseChange
import Definitions.hex_97.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisRepUniqueBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition


