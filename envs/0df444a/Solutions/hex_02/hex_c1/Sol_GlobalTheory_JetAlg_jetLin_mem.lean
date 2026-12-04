-- Prove2me | solution 1 for GlobalTheory.JetAlg.jetLin_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:19:58.946155+00:00
-- url     : https://prove2.me/submissions/a11345ba-1477-48c2-9019-aa5c54ab5e2c

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_ed.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JetOperatorBideterminantBasisReprIsAlgebraic
import Theorems.hex_21.hex_f5.Thm_GlobalTheory_JetAlg_monomial_mem
import Theorems.hex_1b.hex_71.Thm_GlobalTheory_JetAlg_coeff_isAlgebraic
import Theorems.hex_ee.hex_97.Thm_GlobalTheory_JetAlg_jetLin_monomial
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Ker MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.JetAlg
open Formalism.L2.DIV Formalism.BasicNotions
variable {ι : Type} [Fintype ι] {a b : ℕ}
namespace GlobalTheory.JetAlg
theorem _root_.solution (J : (DVar ι a b →₀ ℕ) → ℂ) (hJ : ∀ m, IsAlgebraic ℚ (J m))
    {p : MvPolynomial ((ι × Fin b × Fin b) ⊕ DVar ι a b) ℂ} (hp : p ∈ algPol _) :
    jetLin J p ∈ algPol (ι × Fin b × Fin b) := by
  rw [p.as_sum, map_sum]
  refine sum_mem fun m _ => ?_
  rw [jetLin_monomial]
  exact monomial_mem _ ((coeff_isAlgebraic hp m).mul (hJ _))
end GlobalTheory.JetAlg
