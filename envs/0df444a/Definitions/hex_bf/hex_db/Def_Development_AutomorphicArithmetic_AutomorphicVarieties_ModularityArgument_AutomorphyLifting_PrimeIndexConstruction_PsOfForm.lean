-- Prove2me | Definitions.hex_bf.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_PrimeIndexConstruction_PsOfForm
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_PrimeIndexConstruction_PsOfForm
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T15:19:45.493918+00:00
-- url     : https://prove2.me/theorems/bfdba3dc-8848-5ec9-a8b2-d05ba5e832d5
-- title:
--   Ps Of Form
-- statement:
--   Definitions and structural lemmas for Ps Of Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/AutomorphyLifting/PrimeIndexConstruction/PsOfForm.lean

import Definitions.hex_5a.hex_9f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_PrimeIndexConstruction_LocTrans
import Definitions.hex_01.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_JacqOfU
import Batteries.Tactic.OpenPrivate
import Theorems.hex_33.hex_58.Thm_Formalism_FourierDecayAlt_P_ClosureOperators_gen
import Theorems.hex_bf.hex_c2.Thm_Formalism_FourierDecayAlt_P_G9_gen
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_79.hex_41.Thm_Formalism_FourierDecayAlt_P_LieBracketMultiplication_pi_pow
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_14.hex_d7.Thm_Formalism_IncomingBounds_Cay_gen
import Theorems.hex_01.hex_4b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SC_gen
import Theorems.hex_88.hex_f7.Thm_Formalism_L2_Ker_unit_mem
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_a8.hex_dd.Thm_GlobalTheory_NewPrime_UnivCocycle_tors
import Theorems.hex_d1.hex_a0.Thm_GlobalTheory_SS_Dil_tors
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N GlobalTheory.CuspRep
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Base UpperTheory.V.Sd ValuativeRel
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.V.Z.Win.Birth
end UpperTheory.V.Z.Win.Birth


