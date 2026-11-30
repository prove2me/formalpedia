-- Prove2me | solution 1 for PI.ComplexConjugateDerivative.hasDerivAt_D_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:18:45.147226+00:00
-- url     : https://prove2.me/submissions/88cf1517-cc45-473e-a3a3-64e79dff830c

import Definitions.hex_2b.hex_65.Def_Formalism_HermitianCurvature_FiniteOrderIntersectionInSmooth
import Definitions.hex_af.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSecondOrder_HasDerivAtDOf
import Theorems.hex_96.hex_3d.Thm_PI_ComplexConjugateDerivative_hasDerivAt_D
import Theorems.hex_fe.hex_5e.Thm_PI_ComplexConjugateDerivative_D_eq_fderiv
import Theorems.hex_50.hex_23.Thm_PI_ComplexConjugateDerivative_ss_rep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
noncomputable section
open PI PI.ComplexConjugateDerivative
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt
variable {k r : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace PI.ComplexConjugateDerivative
theorem _root_.solution {b : Bool} {X g : B.Mat k r} {f : B.Mat k r → E} (hf : SS k r f)
    (hg : g ∈ B.GV k r) (hX : B.inLie k r X) :
    HasDerivAt (fun t : ℝ => f (cv b X g t)) (D b X f g) 0 := by
  obtain ⟨U, f', hU, hgU, hd, hfe⟩ := ss_rep hf hg
  rw [D_eq_fderiv hU hgU hg hfe hd hX]
  exact hasDerivAt_D hU hgU hg hfe hd hX
end PI.ComplexConjugateDerivative
