-- Prove2me | Definitions.hex_60.hex_fa.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_NormSubLeOne
-- name    : Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_NormSubLeOne
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T16:13:15.447479+00:00
-- url     : https://prove2.me/theorems/60fabeb5-8499-5055-be36-7f7374420a58
-- title:
--   Norm Sub Le One
-- statement:
--   Definitions and structural lemmas for Norm Sub Le One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/LangPolynomials/NormSubLeOne.lean

import Definitions.hex_e5.hex_d7.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_FixedIntegersIsUnitOfNotMemPrimeSpan
import Definitions.hex_5a.hex_5f.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_IntShift
import Definitions.hex_ef.hex_12.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_DvdOfNormLe
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_4d.hex_cc.Thm_GlobalTheory_Fc_Row_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_25.hex_bb.Thm_GlobalTheory_TateTop_IsCoc_map
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.Col UpperTheory.Kd.C7
noncomputable section
namespace UpperTheory.Kd.C7.C2
variable {l : ℕ} [Fact l.Prime]
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {A : ValuationSubring Ω} {j : Ω →+* Qbar l} (Φ : Fr l A j) {c : Coef l} (β : Bas c)
def abelian₂ (D : Fin β.d → PowerSeries Φ.R) : PowerSeries ℂ_[l] :=
  ∑ i, PowerSeries.C (algebraMap (PadicAlgCl l) ℂ_[l] (β.val i)) * PowerSeries.map Φ.jh (D i)
end UpperTheory.Kd.C7.C2


