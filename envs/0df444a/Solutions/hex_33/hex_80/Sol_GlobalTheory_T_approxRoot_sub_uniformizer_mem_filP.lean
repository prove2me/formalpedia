-- Prove2me | solution 1 for GlobalTheory.T.approxRoot_sub_uniformizer_mem_filP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:39:20.98278+00:00
-- url     : https://prove2.me/submissions/2fccdaa4-f1a8-465f-bb8a-bd09e6716c58

import Mathlib
import Definitions.hex_47.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ApproxRootSubUniformizerMemFilP
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_98.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ApproxRootSubUniformizerMemFilPStatement
import Theorems.hex_bd.hex_e8.Thm_GlobalTheory_BSP_approxRoot_sub_mem_fil


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (C : Core l) (n m : ℕ) (q : bk.S), bk.E ∣ q - (l : bk.S) ^ m * X → bk.E ^ n ∣ Polynomial.eval₂ PowerSeries.C q (bk.Ep.scaleRoots ((l : Wq l bk.a) ^ m)) → aDp l (bk.ev q) - (l : Per.BdRp l) ^ m * C.o (((bk.str.symm (Ideal.Quotient.mk _ X) : ↥(OL K)) : ↥K.1) : Om l) ∈ Per.FilP l n := by
  first | exact @GlobalTheory.BSP.approxRoot_sub_mem_fil | exact GlobalTheory.BSP.approxRoot_sub_mem_fil | (intros; apply GlobalTheory.BSP.approxRoot_sub_mem_fil <;> assumption)
end _root_.GlobalTheory.T
