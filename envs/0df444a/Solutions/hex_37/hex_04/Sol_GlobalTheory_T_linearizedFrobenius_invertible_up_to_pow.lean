-- Prove2me | solution 1 for GlobalTheory.T.linearizedFrobenius_invertible_up_to_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T18:29:24.495472+00:00
-- url     : https://prove2.me/submissions/fbb52bd0-3d69-47fa-937f-7ddf98e0dfef

import Mathlib
import Definitions.hex_f7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearizedFrobeniusInvertibleUpToPow
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_3c.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearizedFrobeniusInvertibleUpToPowStatement
import Theorems.hex_18.hex_4c.Thm_GlobalTheory_BSP_LinFrob_linFrob_inv_pow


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
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (d : ℕ) (S : Strat bk d) (B : Obj l ↥(OL K)) (N : Type) [AddCommGroup N] [Module B.A N] (V : Eval S B N) (t : B.A), t ∈ B.I → ∀ Ψ : N →ₛₗ[B.D.φ] N, IsPsi V t Ψ → ∀ (P : Type) [AddCommGroup P] [Module B.A P] (u : N →ₛₗ[B.D.φ] P), SemiBC u → ∀ L : P →ₗ[B.A] N, (∀ x, L (u x) = Ψ x) → ∃ n : ℕ, (∀ y, L y = 0 → t ^ n • y = 0) ∧ ∀ x, ∃ y, L y = t ^ n • x := by
  first | exact @GlobalTheory.BSP.LinFrob.linFrob_inv_pow | exact GlobalTheory.BSP.LinFrob.linFrob_inv_pow | (intros; apply GlobalTheory.BSP.LinFrob.linFrob_inv_pow <;> assumption)
end _root_.GlobalTheory.T
