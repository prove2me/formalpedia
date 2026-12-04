-- Prove2me | solution 1 for UpperTheory.Lit.Car.lgG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:33:01.758524+00:00
-- url     : https://prove2.me/submissions/0ce18818-6796-410c-96d9-22f6b5610493

import Definitions.hex_2e.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_LocalGlobalOfIwahori
import Definitions.hex_c9.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PstAndWdAtOfIsRegAlg_127de3d2cd85db43
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_32.hex_ff.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CuspidalSupport_GaloisStatementWeakOfFull
import Definitions.hex_0a.hex_8e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CuspidalSupport_CuspOfCq
import Theorems.hex_7c.hex_65.Thm_UpperTheory_Lit_Car_CQ_of_eq
import Theorems.hex_a4.hex_42.Thm_UpperTheory_Lit_Car_Cusp_of_eq
import Theorems.hex_d9.hex_95.Thm_UpperTheory_Lit_Car_RelA_of_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.MainNotions.N
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Car
namespace UpperTheory.Lit.Car
theorem _root_.solution (H : GlobalTheory.GalOfCusp.LocalGlobalAboveL) : LG :=
  fun E Ω _ _ _ _ _ _ l _ ι a ha π hc hr r wt HT hG P AI hT w hw A h O _ _ _ Bw hj σ hσ rc hrc =>
    CQ.of_eq (H E Ω l ι a ha π hc hr r wt HT hG P AI hT w hw A h O Bw hj σ hσ rc hrc)
end UpperTheory.Lit.Car
