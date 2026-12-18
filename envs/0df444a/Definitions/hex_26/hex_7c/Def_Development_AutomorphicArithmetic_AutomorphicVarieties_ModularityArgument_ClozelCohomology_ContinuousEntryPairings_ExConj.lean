-- Prove2me | Definitions.hex_26.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClozelCohomology_ContinuousEntryPairings_ExConj
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClozelCohomology_ContinuousEntryPairings_ExConj
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T10:53:12.617486+00:00
-- url     : https://prove2.me/theorems/267c59ce-cc47-5272-9e1b-7f6ee97fb2d6
-- title:
--   Ex Conj
-- statement:
--   Definitions and structural lemmas for Ex Conj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClozelCohomology/ContinuousEntryPairings/ExConj.lean

import Mathlib
import Definitions.hex_53.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_GalUnitary
import Definitions.hex_6f.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BcDefs
import Definitions.hex_2a.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PartsSign
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp GlobalTheory.UnitaryBC UpperTheory.V UpperTheory.V.Af
namespace GlobalTheory.ConjElOverReal
end GlobalTheory.ConjElOverReal


