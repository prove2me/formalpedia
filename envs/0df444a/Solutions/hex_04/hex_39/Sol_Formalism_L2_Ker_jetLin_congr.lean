-- Prove2me | solution 1 for Formalism.L2.Ker.jetLin_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:43:09.960003+00:00
-- url     : https://prove2.me/submissions/40c0dd7e-f3c6-43d4-909f-7ccfa9cbd9d5

import Mathlib
import Definitions.hex_94.hex_8f.Def_Formalism_LocalToGlobal_KernelLattices_JetFieldLeKR
import Definitions.hex_8a.hex_d5.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_ComplexMultiplication_ExtEmbEquivComp
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_d9.hex_02.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_JetsRationalOfKernelRationality
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_0c.hex_c0.Thm_Formalism_L2_Ker_jetLin_monomial
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_32.hex_b5.Thm_P2M_Formalism_BasicNotions_Examples__CD_Chart_injOn_8b27bc3b6990


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.MainNotions
open MvPolynomial Formalism.L2.DIV
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {a b : ℕ}
namespace Formalism.L2.Ker
theorem _root_.solution (J J' : (DVar ι a b →₀ ℕ) → K) (R : MvPolynomial ((ι × Fin b × Fin b) ⊕ DVar ι a b) K)
    (h : ∀ s ∈ R.support, J (s.comapDomain Sum.inr Sum.inr_injective.injOn) = J' (s.comapDomain Sum.inr Sum.inr_injective.injOn)) :
    jetLin J R = jetLin J' R := by
  rw [R.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [jetLin_monomial, jetLin_monomial, h s hs]
end Formalism.L2.Ker
