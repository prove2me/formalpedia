-- Prove2me | solution 1 for GlobalTheory.GO.eval_jetMap_jetC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T21:09:34.211972+00:00
-- url     : https://prove2.me/submissions/6567a862-7553-446a-9582-f9bc1e4a2553

import Mathlib
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalRingCardinality_DataForms
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TrueWtAddSSNonneg
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GO
open NumberField Formalism.L2.Col Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Forms
open MvPolynomial Formalism.L2.Ker
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {a b : ℕ}
namespace GlobalTheory.GO
theorem _root_.solution (D : D7) {a b : ℕ} (cD : D.what₂.Tau → ℂ) (G : Formalism.MainNotions.TaylorLogMetric.VC D a b → ℂ)
    (Q : MvPolynomial (Formalism.MainNotions.GL3Theta.FrV D a) ℂ) (y' : D.what₂.Tau → Matrix (Fin b) (Fin b) ℂ) :
    eval (fun v : D.what₂.Tau × Fin b × Fin b => y' v.1 v.2.1 v.2.2) (jetMap (jetC cD G) 0 Q) =
      Formalism.MainNotions.GL3Theta.applyAt0 D (Formalism.MainNotions.GL3Theta.polD D cD Q y') G := by
  refine (eval_jetMap cD (derivAt0 G) Q y').trans (Finset.sum_congr rfl fun q _ => ?_)
  have h0 : (q.prod fun _ n => (n.factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h1 : (Formalism.MainNotions.TaylorLogMetric.coordV D : _ → Formalism.MainNotions.TaylorLogMetric.VC D a b) = coordX := by
    funext k τ i j
    unfold Formalism.MainNotions.TaylorLogMetric.coordV coordX
    congr
  rw [Formalism.MainNotions.TaylorLogMetric.taylor, mul_assoc, mul_div_cancel₀ _ h0, h1]
  rfl
end GlobalTheory.GO
