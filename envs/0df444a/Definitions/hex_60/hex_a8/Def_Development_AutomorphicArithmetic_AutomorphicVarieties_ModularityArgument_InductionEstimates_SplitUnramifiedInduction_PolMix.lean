-- Prove2me | Definitions.hex_60.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SplitUnramifiedInduction_PolMix
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SplitUnramifiedInduction_PolMix
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T02:42:39.13797+00:00
-- url     : https://prove2.me/theorems/60a819d5-e6bd-5f0f-a055-e1773cec4e87
-- title:
--   Pol Mix
-- statement:
--   Definitions and structural lemmas for Pol Mix, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/SplitUnramifiedInduction/PolMix.lean

import Definitions.hex_ce.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SplitUnramifiedInduction_SplitOfDecAlt
import Definitions.hex_84.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_AlgOfCyc
import Definitions.hex_a4.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_CyclotomicCharConjInvariant
import Definitions.hex_37.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ComplexConjugationsAreConjugate
import Definitions.hex_2f.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AdTransfer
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
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.CuspRep GlobalTheory.GalOfCusp
open UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd UpperTheory.V.Ws UpperTheory.V.Base UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.E
open scoped Matrix


