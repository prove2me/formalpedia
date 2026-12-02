-- Prove2me | solution 1 for Formalism.L2.Th1.F.goodModelLattice
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T10:42:11.167767+00:00
-- url     : https://prove2.me/submissions/eaca1a04-d23d-4d35-b969-9ead319b8b1d

import Definitions.hex_57.hex_8e.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EisensteinRecursion
import Definitions.hex_4a.hex_37.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_HeckeKernelIntegralValue
import Definitions.hex_a3.hex_e1.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_HeckeKernelCellContinuous
import Definitions.hex_91.hex_b0.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_HeckeKernelLineZero
import Definitions.hex_45.hex_7c.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_EisensteinS2LimitFormulaOfHkLimit
import Definitions.hex_fd.hex_de.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_TaylorEvenTheta
import Definitions.hex_74.hex_89.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_AreaCov
import Definitions.hex_77.hex_b7.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_GoodModelLatticeGen
import Definitions.hex_d9.hex_de.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_GoodModelLattice
import Theorems.hex_99.hex_4e.Thm_Formalism_L2_Th1_F_wpNumDen
import Theorems.hex_87.hex_2b.Thm_Formalism_L2_Th1_F_pOfLattice
import Theorems.hex_a7.hex_bf.Thm_Formalism_L2_Th1_F_goodModelLattice_of
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F
theorem solution : GoodModelLattice := by
  first
  | exact (Formalism.L2.Th1.F.goodModelLattice_of Formalism.L2.Th1.F.pOfLattice Formalism.L2.Th1.F.wpNumDen)
  | (intros; exact (Formalism.L2.Th1.F.goodModelLattice_of Formalism.L2.Th1.F.pOfLattice Formalism.L2.Th1.F.wpNumDen))
  | (apply Formalism.L2.Th1.F.goodModelLattice_of <;> first | assumption | infer_instance)
