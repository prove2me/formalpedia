-- Prove2me | Definitions.hex_6a.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_IntegralDeterminants_RootBound
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_IntegralDeterminants_RootBound
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T15:01:52.224324+00:00
-- url     : https://prove2.me/theorems/6a5c2074-fb19-5419-9349-b68e066ce627
-- title:
--   Root Bound
-- statement:
--   Definitions and structural lemmas for Root Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/IntegralDeterminants/RootBound.lean

import Definitions.hex_3d.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_IntegralDeterminants_PlaceConjAlt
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
open NumberField IsDedekindDomain Matrix Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions.N GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.GalOfCusp UpperTheory.V.Af
open scoped Classical


