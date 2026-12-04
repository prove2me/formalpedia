-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.HilbertSchmidtNorm.globalCores
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T14:17:52.568876+00:00
-- url     : https://prove2.me/submissions/b034b9f7-ffa5-4047-a07c-d571bb09296f

import Definitions.hex_15.hex_24.Def_Formalism_HermitianCurvature_StatementPB
import Definitions.hex_6a.hex_91.Def_Formalism_HermitianCurvature_HeisenbergConjugationMeasurePreserving
import Definitions.hex_88.hex_0e.Def_Formalism_LatticeRigidity_HeightMinimum_SqrtAbsNormLeProd
import Definitions.hex_55.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SecondDerivativeHolds
import Theorems.hex_de.hex_27.Thm_Formalism_FourierDecayAlt_Final_counting_theorem
import Theorems.hex_73.hex_1c.Thm_Formalism_FourierDecayAlt_Final_field_extension_degree_facts
import Theorems.hex_fb.hex_dd.Thm_Formalism_FourierDecayAlt_Final_ideal_norm_formula
import Theorems.hex_c7.hex_ba.Thm_Formalism_FourierDecayAlt_Final_ideals_match
import Theorems.hex_f2.hex_36.Thm_Formalism_FourierDecayAlt_Final_jx_formGivesMain
import Theorems.hex_7d.hex_ab.Thm_Formalism_FourierDecayAlt_Final_jx_frameProducts
import Theorems.hex_1c.hex_5d.Thm_Formalism_FourierDecayAlt_Final_jx_globPositive
import Theorems.hex_cf.hex_cd.Thm_Formalism_FourierDecayAlt_Final_jx_instLatticeSums
import Theorems.hex_e5.hex_f6.Thm_Formalism_FourierDecayAlt_Final_jx_instSizes
import Theorems.hex_92.hex_6a.Thm_Formalism_FourierDecayAlt_Final_jx_latticeSumsJoint
import Theorems.hex_64.hex_3c.Thm_Formalism_FourierDecayAlt_Final_jx_poissonJoint
import Theorems.hex_c0.hex_16.Thm_Formalism_FourierDecayAlt_Final_jx_poissonStepJoint
import Theorems.hex_a5.hex_79.Thm_Formalism_FourierDecayAlt_Final_jx_sizesToRecursion
import Theorems.hex_d9.hex_a9.Thm_Formalism_FourierDecayAlt_Final_jx_xIsLamOne
import Theorems.hex_ef.hex_c6.Thm_Formalism_FourierDecayAlt_Final_lattices_general_position_bound
import Theorems.hex_9e.hex_72.Thm_Formalism_FourierDecayAlt_Final_poisson_summation_text
import Theorems.hex_bd.hex_ec.Thm_Formalism_FourierDecayAlt_Final_sz_sizesMain
import Theorems.hex_f9.hex_f6.Thm_Formalism_FourierDecayAlt_Final_tc_densChain
import Theorems.hex_0a.hex_d0.Thm_Formalism_FourierDecayAlt_Final_tc_densLeTwo
import Theorems.hex_ee.hex_e7.Thm_Formalism_FourierDecayAlt_Final_tc_densSize
import Theorems.hex_38.hex_1a.Thm_Formalism_FourierDecayAlt_Final_tc_densSum
import Theorems.hex_2e.hex_4e.Thm_Formalism_FourierDecayAlt_Final_tc_domScaleTop
import Theorems.hex_a2.hex_f1.Thm_Formalism_FourierDecayAlt_Final_tc_recHypScaleTop
import Theorems.hex_cb.hex_ee.Thm_Formalism_FourierDecayAlt_Final_tc_recursionWithDens
import Theorems.hex_90.hex_e4.Thm_Formalism_FourierDecayAlt_Final_tc_sumBoundMax
import Theorems.hex_b6.hex_c0.Thm_Formalism_FourierDecayAlt_Final_tc_theoremAAfter
import Theorems.hex_bb.hex_1f.Thm_Formalism_SA_P_smoothedSumBound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.HilbertSchmidtNorm
open Formalism.FourierDecayAlt.PB Finset NumberField
open scoped ComplexOrder ComplexConjugate
open Classical
namespace Formalism.FourierDecayAlt.P.HilbertSchmidtNorm
theorem _root_.solution : Formalism.FourierDecayAlt.PB.GlobalCores :=
  ⟨Formalism.FourierDecayAlt.Final.tc_theoremAAfter,
   Formalism.FourierDecayAlt.Final.tc_recursionWithDens,
   Formalism.FourierDecayAlt.Final.tc_domScaleTop,
   Formalism.FourierDecayAlt.Final.tc_sumBoundMax,
   Formalism.FourierDecayAlt.Final.tc_recHypScaleTop,
   Formalism.FourierDecayAlt.Final.tc_densSum,
   Formalism.FourierDecayAlt.Final.tc_densLeTwo,
   Formalism.FourierDecayAlt.Final.tc_densSize,
   Formalism.FourierDecayAlt.Final.tc_densChain,
   Formalism.FourierDecayAlt.Final.poisson_summation_text,
   Formalism.FourierDecayAlt.Final.jx_poissonJoint,
   Formalism.FourierDecayAlt.Final.jx_poissonStepJoint,
   Formalism.SA.P.smoothedSumBound,
   Formalism.FourierDecayAlt.Final.lattices_general_position_bound,
   Formalism.FourierDecayAlt.Final.ideals_match,
   Formalism.FourierDecayAlt.Final.ideal_norm_formula,
   Formalism.FourierDecayAlt.Final.field_extension_degree_facts,
   Formalism.FourierDecayAlt.Final.jx_frameProducts,
   Formalism.FourierDecayAlt.Final.jx_xIsLamOne,
   Formalism.FourierDecayAlt.Final.jx_latticeSumsJoint,
   Formalism.FourierDecayAlt.Final.jx_instSizes,
   Formalism.FourierDecayAlt.Final.jx_instLatticeSums,
   Formalism.FourierDecayAlt.Final.sz_sizesMain,
   Formalism.FourierDecayAlt.Final.jx_sizesToRecursion,
   Formalism.FourierDecayAlt.Final.jx_globPositive,
   Formalism.FourierDecayAlt.Final.counting_theorem,
   Formalism.FourierDecayAlt.Final.jx_formGivesMain⟩
end Formalism.FourierDecayAlt.P.HilbertSchmidtNorm
