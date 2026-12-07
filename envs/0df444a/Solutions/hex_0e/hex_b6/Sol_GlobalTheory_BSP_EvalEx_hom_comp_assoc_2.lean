-- Prove2me | solution 2 for GlobalTheory.BSP.EvalEx.hom_comp_assoc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:32:51.601978+00:00
-- url     : https://prove2.me/submissions/a6ffe9f1-2b86-4e20-8bd2-0a958f902a83

import Mathlib
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_f8.hex_36.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormLeOneOfMemOL
import Definitions.hex_26.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RealisesUnitPow
import Definitions.hex_17.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemilinearProjectiveModuleComposeStatement
import Definitions.hex_8f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFiniteProjectiveDescentPrismCoverStatement
import Definitions.hex_bd.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StableAndCoverPrismHomOfPushoutStatement
import Definitions.hex_e2.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrismCoverReceivingBreuilKisinStatement
import Definitions.hex_be.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismCoverInjectiveAndDescentStatement
import Definitions.hex_01.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StratifiedCoordinatesOfPrismCoverStatement
import Definitions.hex_dd.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsStratifiedPhiModuleValue
import Theorems.hex_38.hex_9b.Thm_GlobalTheory_BSP_LevH_hom_comp_assoc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.EvalEx
theorem solution {l : ℕ} {R : Type} [CommRing R] {X Y Z W : Obj l R} (p : Hom Z W) (q : Hom Y Z)
    (r : Hom X Y) : (p.comp q).comp r = p.comp (q.comp r) := by 
  first | rfl | (ext; simp [add_assoc, mul_assoc]) | simp [add_assoc, mul_assoc] | ring
