-- Prove2me | solution 1 for GlobalTheory.HilbertThetaSeries.OrbitAvg.gr_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T18:23:00.952935+00:00
-- url     : https://prove2.me/submissions/08271f38-ac23-45fe-b4a5-4023255fa168

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_45.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_SlashAddSmulPow
import Definitions.hex_29.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_HilbertSlashUnnormalizedConstMul
import Definitions.hex_ea.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_HilbertHolomorphicUnnormalizedSlashOfPos
import Definitions.hex_53.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_HilbertModerateGrowthUnnormalizedSlash
import Definitions.hex_47.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_HilbertSlashRationalMatrixProperties
import Definitions.hex_a8.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_HilbertSeedOrbitFiniteAndCongruence
import Definitions.hex_39.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_HilbertQExpPadicCongruencePowPrimePow
import Definitions.hex_4e.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_HilbertQExpPadicBoundAlgebraProperties
import Definitions.hex_26.hex_d8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_ExistsOrbitAverageOfSeedPowersWeight
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_7c.hex_3f.Thm_Formalism_L2_Col_WmSchw_insert
import Theorems.hex_bc.hex_ff.Thm_GlobalTheory_HilbertThetaSeries_Growth_gr_add
import Theorems.hex_25.hex_15.Thm_GlobalTheory_HilbertThetaSeries_Growth_gr_const
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_76.hex_12.Thm_GlobalTheory_ProjVar_CxExt_induction
import Theorems.hex_7e.hex_a8.Thm_GlobalTheory_SS_Dil_gr_add
import Theorems.hex_84.hex_28.Thm_GlobalTheory_SS_Smoothening_Cov_empty
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_TwSys_SlopeTestRemainingChoices_empty
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.OrbitAvg
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.HilbertThetaSeries.OrbitAvg
theorem _root_.solution {α : Type} (T : Finset α) (u : α → Hn F → ℂ) (hu : ∀ a ∈ T, Gr (u a)) :
    Gr (∑ a ∈ T, u a) := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Growth.gr_const 0
  | insert a T ha ih =>
    rw [Finset.sum_insert ha]
    exact Growth.gr_add (hu a (Finset.mem_insert_self a T)) (ih fun b hb => hu b (Finset.mem_insert_of_mem hb))
end GlobalTheory.HilbertThetaSeries.OrbitAvg
