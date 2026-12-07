-- Prove2me | solution 1 for GlobalTheory.T.exists_kernel_vector_mem_OE_of_frobenius_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:52:09.63342+00:00
-- url     : https://prove2.me/submissions/6ab866f8-c141-4bc2-85fe-13e6c1b33e7e

import Mathlib
import Definitions.hex_f4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKernelVectorMemOEOfFrobeniusStable
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_6b.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKernelVectorMemOEOfFrobeniusStableStatement
import Theorems.hex_15.hex_b2.Thm_GlobalTheory_BSP_exists_ker_vector_mem_OE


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (d : ℕ) (Y A : Matrix (Fin d) (Fin d) (Cb l)), A.det ≠ 0 → (∀ i j, A i j ∈ bk.OE.map (WittVector.constantCoeff (p := l) (R := Cb l))) → Y.map (frobenius (Cb l) l) = Y * A → (∀ g : ↥(GK K), bk.FixFlat g → ∃ R : Matrix (Fin d) (Fin d) (Cb l), IsUnit R ∧ R * Y.map (autCb l (galTilt l (g : GQ l))) = Y) → Y.det = 0 → ∃ v : Fin d → Cb l, v ≠ 0 ∧ (∀ i, v i ∈ bk.OE.map (WittVector.constantCoeff (p := l) (R := Cb l))) ∧ Y.mulVec v = 0 := by
  first | exact @GlobalTheory.BSP.exists_ker_vector_mem_OE | exact GlobalTheory.BSP.exists_ker_vector_mem_OE | (intros; apply GlobalTheory.BSP.exists_ker_vector_mem_OE <;> assumption)
end _root_.GlobalTheory.T
