-- Prove2me | solution 1 for UpperTheory.Gal.Lim.limFinOdd_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-17T23:55:18.050357+00:00
-- url     : https://prove2.me/submissions/af393c42-1caf-4f92-939d-d9e3dd448e02

import Definitions.hex_03.hex_5e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TraceLimits_ExistsTraceLimit
import Definitions.hex_6d.hex_6c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TraceLimits_SlopeTestRemainingChoices
import Definitions.hex_1a.hex_45.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LimWUOfSeeds
import Definitions.hex_64.hex_77.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AutomorphicLevelAwayNonsplit
import Definitions.hex_91.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalOperatorsExist
import Definitions.hex_d2.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClosedAtL
import Definitions.hex_8a.hex_ca.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TraceLimits_LimFinOddOf
import Theorems.hex_b4.hex_7f.Thm_UpperTheory_Gal_Lim_limWU4_of
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.Published GlobalTheory.AboveL GlobalTheory.CongL
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Lim
namespace UpperTheory.Gal.Lim
theorem _root_.solution (h : SeedFinOdd) (h' : CongFinOdd) : LimFinOdd := limWU4_of _ _ _ _ h h'
end UpperTheory.Gal.Lim
