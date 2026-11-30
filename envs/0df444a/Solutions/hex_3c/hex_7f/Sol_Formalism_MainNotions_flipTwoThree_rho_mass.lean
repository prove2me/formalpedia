-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.rho_mass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:34:58.013664+00:00
-- url     : https://prove2.me/submissions/8d65d7be-c16d-4416-af81-a78b75482f0b

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_56.hex_fa.Thm_Formalism_MainNotions_flipTwoThree_rho_nonneg
import Theorems.hex_c8.hex_3d.Thm_Formalism_MainNotions_flipTwoThree_gauss_mass

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField MeasureTheory Complex
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (D : D7) (i : ℕ) (s : D.what₂.LL →+* ℂ) :
    ∫⁻ w, ENNReal.ofReal (rho D i s w) ∂(dz D i s) = 1 := by
  have hom : ∀ g : Gx D i, 0 < D.gx.Om g.1 s := fun g => D.gx.Om_pos g.1 s
  have ha : ∀ g : Gx D i, 0 < 2 / D.gx.Om g.1 s := fun g => div_pos two_pos (hom g)
  have e : (rho D i s) = fun w => 2 ^ Fintype.card (Gx D i) *
      ∏ g, Real.exp (-((2 / D.gx.Om g.1 s) * ‖w g‖ ^ 2)) := by
    funext w
    unfold rho Hq
    rw [← Real.exp_sum, Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun g _ => ?_
    have := hom g
    have := Real.pi_pos
    field_simp
  have hint : Integrable (rho D i s) volume := by
    rw [e]
    exact (gauss_mass (Gx D i) _ ha).1.const_mul _
  have hval : ∫ w, rho D i s w = 2 ^ Fintype.card (Gx D i) * ∏ g : Gx D i, ((2 / D.gx.Om g.1 s)⁻¹ * Real.pi) := by
    rw [e, integral_const_mul, (gauss_mass (Gx D i) _ ha).2]
  unfold dz
  rw [lintegral_smul_measure, ← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun w => rho_nonneg D i s w), hval, smul_eq_mul,
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun g _ => by have := hom g; positivity)]
  rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    Finset.prod_eq_one, ENNReal.ofReal_one]
  intro g _
  have := hom g
  have := Real.pi_pos
  field_simp
end Formalism.MainNotions.flipTwoThree
