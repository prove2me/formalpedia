-- Prove2me | solution 2 for GlobalTheory.T.witt_twist_invariant_basis_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:23:42.341723+00:00
-- url     : https://prove2.me/submissions/e8a0f836-994e-47c6-af3a-c882053ae3ac

import Mathlib
import Definitions.hex_ef.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WittTwistInvariantBasisChange
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_c3.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WittTwistInvariantBasisChangeStatement
import Theorems.hex_ea.hex_24.Thm_GlobalTheory_HWL_EtMem_fixed_mem_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (K : FinExt l) (s : ℕ) (LL : FinExt l), Good K s LL → ∀ (Γ : GamS P K s LL) (R : WSer Γ) (I : IoS AI R), IoW I → ∀ (E : WEt I) (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (q : ℕ) (x : Fin q → TW (RW LL) T) (A : Matrix (Fin q) (Fin q) R.EE), IsUnit A → (∀ g : ↥(GK K), P.χQ (g : GQ l) = 1 → ∀ i, TWact (AI.gRW LL (g : GQ l)) T g (x i) = x i) → (∀ j, TWmap (φRW LL) T (x j) = ∑ i, TensorProduct.map (LinearMap.mulLeft ↥(OL LL) (I.ioE (A i j) : RW LL)) (LinearMap.id : ↥T.L.T →ₗ[↥(OL LL)] ↥T.L.T) (x i)) → ∀ i, x i ∈ Set.range (E.jD T) := by
  first | exact @GlobalTheory.HWL.EtMem.fixed_mem_range | exact GlobalTheory.HWL.EtMem.fixed_mem_range | (intros; apply GlobalTheory.HWL.EtMem.fixed_mem_range <;> assumption)
end _root_.GlobalTheory.T
