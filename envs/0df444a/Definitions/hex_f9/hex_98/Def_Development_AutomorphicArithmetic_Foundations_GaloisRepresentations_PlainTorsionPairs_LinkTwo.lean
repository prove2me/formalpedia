-- Prove2me | Definitions.hex_f9.hex_98.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PlainTorsionPairs_LinkTwo
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PlainTorsionPairs_LinkTwo
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T16:39:03.463884+00:00
-- url     : https://prove2.me/theorems/f99849ad-4a49-5fab-bc5e-800eafff3402
-- title:
--   Link Two
-- statement:
--   Definitions and structural lemmas for Link Two, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PlainTorsionPairs/LinkTwo.lean

import Definitions.hex_85.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_LinkEx
import Theorems.hex_40.hex_9c.Thm_Formalism_FourierDecayAlt_P_NFx3_dec_of
import Theorems.hex_ed.hex_bc.Thm_Formalism_IndefR_RecTie_ProjTie_eq_of_mem
import Theorems.hex_c5.hex_7b.Thm_Formalism_MainNotions_ExistsIdealDenominator_exists_conj
import Theorems.hex_db.hex_76.Thm_GlobalTheory_BXOf_val_nat
import Theorems.hex_ec.hex_c8.Thm_GlobalTheory_CompRat_Weber_exists_conj
import Theorems.hex_fc.hex_de.Thm_GlobalTheory_ConjPoly_exists_conj
import Theorems.hex_50.hex_d5.Thm_GlobalTheory_EmbThroughCompletion_exists_conj
import Theorems.hex_84.hex_e3.Thm_GlobalTheory_EmbUnitBallConj_exists_conj
import Theorems.hex_9d.hex_16.Thm_GlobalTheory_EtaConjExist_exists_conj
import Theorems.hex_b8.hex_4a.Thm_GlobalTheory_EtaProduct_exists_conj
import Theorems.hex_c6.hex_bb.Thm_GlobalTheory_GLp_OneLabel_exists_conj
import Theorems.hex_5f.hex_06.Thm_GlobalTheory_LFun_IsInertChart_exists_conj
import Theorems.hex_97.hex_82.Thm_GlobalTheory_LFun_IsSplitChart_exists_conj
import Theorems.hex_a1.hex_07.Thm_GlobalTheory_LevSplit_exists_conj
import Theorems.hex_e9.hex_19.Thm_GlobalTheory_LocalConditionCount_exists_conj
import Theorems.hex_63.hex_46.Thm_GlobalTheory_LocalConjugacy_exists_conj
import Theorems.hex_f8.hex_78.Thm_GlobalTheory_NormSum_RepAt_val_nat
import Theorems.hex_26.hex_89.Thm_GlobalTheory_ThetaCoord_exists_conj
import Theorems.hex_17.hex_ff.Thm_GlobalTheory_TripleLocal_exists_conj
import Theorems.hex_03.hex_1d.Thm_GlobalTheory_UU_Weight_exists_conj
import Theorems.hex_c2.hex_85.Thm_GlobalTheory_UnRep_NormOne_exists_conj
import Theorems.hex_e8.hex_d3.Thm_PI_UnitaryGroupMassFormula_ScXuExists_Gl_val_nat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws GlobalTheory.GalOfCusp UpperTheory.V.Ws.Lk


