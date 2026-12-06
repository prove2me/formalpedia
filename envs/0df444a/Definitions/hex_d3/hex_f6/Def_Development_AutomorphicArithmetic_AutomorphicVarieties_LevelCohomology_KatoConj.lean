-- Prove2me | Definitions.hex_d3.hex_f6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_KatoConj
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_KatoConj
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T18:59:56.481709+00:00
-- url     : https://prove2.me/theorems/d3f69dd4-50c5-5794-922a-97e163a3d3f4
-- title:
--   Kato Conj
-- statement:
--   Definitions and structural lemmas for Kato Conj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/KatoConj.lean

import Mathlib
import Definitions.hex_ad.hex_d8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_QuotRepMk
import Definitions.hex_45.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_KatoBkMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published.Kato


