-- Prove2me | solution 1 for GlobalTheory.TypeSum.SmoothFrechet.hasDerivAt_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:28:43.835633+00:00
-- url     : https://prove2.me/submissions/a93f3343-ae4c-4700-91ec-b953980e973e

import Mathlib
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_58.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalLog
import Definitions.hex_02.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsClosedDerivativeFamiliesModerateGrowthStatement
import Definitions.hex_ca.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothVectorsModerateGrowthSmoothFrechetRep
import Theorems.hex_e3.hex_6d.Thm_GlobalTheory_TypeSum_SmoothFrechet_act_mul
import Theorems.hex_51.hex_d0.Thm_GlobalTheory_TypeSum_SmoothFrechet_der_act
import Theorems.hex_88.hex_ee.Thm_GlobalTheory_TypeSum_SmoothFrechet_hasDerivAt_act_zero
import Theorems.hex_b5.hex_83.Thm_GlobalTheory_TypeSum_exp_add_smul
import Theorems.hex_9d.hex_09.Thm_GlobalTheory_TypeSum_exp_mem_UJ
import Theorems.hex_ce.hex_63.Thm_GlobalTheory_TypeSum_inv_mul_UJ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open scoped InnerProductSpace Topology
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.SmoothFrechet
variable {n : ℕ} {ε : Fin n → Bool} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ρ : Mx n → (E →L[ℂ] E)}
variable {d : ℕ}
variable {b : Fin d → lie (Jm ε)} {φ : Fin d → (Mx n →ₗ[ℝ] ℝ)}
namespace GlobalTheory.TypeSum.SmoothFrechet
theorem _root_.solution (h : ModRep ε ρ) (X : lie (Jm ε)) (l : List (lie (Jm ε))) (v : Fam ε ρ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => (act h (exp_mem_UJ X.2 t) v).1 l) ((act h (exp_mem_UJ X.2 s) (der ρ X v)).1 l) s := by
  have h1 := hasDerivAt_act_zero h X l (act h (exp_mem_UJ X.2 s) v)
  have e : adInv (exp_mem_UJ X.2 s) X = X := Subtype.ext <| by
    have hc : Commute (X : Mx n) (NormedSpace.exp (s • (X : Mx n))) := ((Commute.refl _).smul_right s).exp_right
    show _ * _ * _ = _
    rw [mul_assoc, hc.eq, ← mul_assoc, inv_mul_UJ (exp_mem_UJ X.2 s), one_mul]
  rw [der_act, e] at h1
  have h2 := HasDerivAt.comp_sub_const s s (by rw [sub_self]; exact h1)
  refine HasDerivAt.congr_of_eventuallyEq h2 (Eventually.of_forall fun t => ?_)
  exact congrArg (fun w : Fam ε ρ => w.1 l) (act_mul h _ _ _ (by rw [← exp_add_smul, sub_add_cancel]) v)
end GlobalTheory.TypeSum.SmoothFrechet
