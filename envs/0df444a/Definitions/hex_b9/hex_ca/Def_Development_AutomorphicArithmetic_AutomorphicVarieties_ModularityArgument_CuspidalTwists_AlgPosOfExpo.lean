-- Prove2me | Definitions.hex_b9.hex_ca.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_AlgPosOfExpo
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_AlgPosOfExpo
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T17:24:30.998999+00:00
-- url     : https://prove2.me/theorems/b9cab553-7a6c-59e2-bb14-155d3402cea5
-- title:
--   Alg Pos Of Expo
-- statement:
--   Definitions and structural lemmas for Alg Pos Of Expo, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/AlgPosOfExpo.lean

import Definitions.hex_f4.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_DefsBad
import Definitions.hex_53.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_GalUnitary
import Definitions.hex_0b.hex_9e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_SymmetricAdjointFrobenius_AdAutQ
import Definitions.hex_24.hex_fd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_DenseRangeUnitsR
import Definitions.hex_84.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_AlgOfCyc
import Definitions.hex_e0.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_GaloisCharacterFrobeniusCompatibility
import Definitions.hex_c6.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AutomorphicCharacters_AuSign
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOne
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_2c.hex_c5.Thm_Formalism_L2_Th1_E_AnaSys_ev_notMem
import Theorems.hex_bf.hex_ae.Thm_Formalism_L2_Th1_F_EndoZ_ev_notMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Polynomial GlobalTheory.CuspRep GlobalTheory.HeckeGal
open GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Base UpperTheory.V.Af UpperTheory.V.Af.Bc UpperTheory.V.Ws UpperTheory.V.Cu UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
open scoped Matrix
end


