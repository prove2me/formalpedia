-- Prove2me | solution 1 for GlobalTheory.BSP.RealMatrix.frobenius_matrix_equation_inverse_scaling
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:53:36.083305+00:00
-- url     : https://prove2.me/submissions/385a1330-f018-4356-9b97-42d2548a631a

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_fc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Imports
import Definitions.hex_a6.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinEvWIsUnitInjectiveDvdStatement
import Definitions.hex_4b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelGaloisComparisonMatrixStatement
import Definitions.hex_92.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TopBasisDiscRegularStatement
import Definitions.hex_e5.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinPeriodIsUnitAndAinfSaturatedStatement
import Definitions.hex_85.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfAdicTopologicalBasisOverBreuilKisinStatement
import Definitions.hex_7a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRealizationMatrixStratifiedPhiModule
import Theorems.hex_5a.hex_db.Thm_GlobalTheory_BSP_RealMatrix_map_smul_hom
import Theorems.hex_29.hex_59.Thm_GlobalTheory_BSP_GalD_map_smul_hom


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
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.RealMatrix
variable {R R' : Type} [CommRing R] [CommRing R'] {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.BSP.RealMatrix
theorem _root_.solution (F : R →+* R) (e t v : R) (hv : v * t = 1) (ht : F t = e * t) (a N : ℕ) (Y A : Matrix n n R)
    (h : e ^ a • Y.map F = Y * A) : e ^ (a + N) • (v ^ N • Y).map F = (v ^ N • Y) * A := by
  have h1 : F v * (e * t) = 1 := by rw [← ht, ← map_mul, hv, map_one]
  have h2 : e * F v = v := by linear_combination v * h1 - (e * F v) * hv
  have h3 : e ^ (a + N) * F v ^ N = v ^ N * e ^ a := by
    rw [pow_add, mul_assoc, ← mul_pow, h2, mul_comm]
  rw [map_smul_hom, map_pow, smul_smul, h3, ← smul_smul, h, Matrix.smul_mul]
end GlobalTheory.BSP.RealMatrix
