-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.PExpFin.kl_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:07:55.377707+00:00
-- url     : https://prove2.me/submissions/c599e3c5-2338-452b-a8e6-24f54686e0ba

import Definitions.hex_ee.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExpNegGlue
import Definitions.hex_52.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermUnipotentIntegralVariant
import Definitions.hex_68.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermAutomorphicCriterion
import Definitions.hex_db.hex_81.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PExpFin
import Theorems.hex_54.hex_8c.Thm_PositivityTheory_Rg_Rs_PExpFin_aT_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Polynomial Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs
open PositivityTheory.Rg.Rs.PExpFin
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ}
namespace PositivityTheory.Rg.Rs.PExpFin
theorem _root_.solution {r : ℕ} {s : ℝ} {p : ℂ[X]} {F : GA E N → ℂ} (h : Kl r s p F) (t : ℝ) :
    Kl r s p (fun g => F (aT E N r t * g)) := by
  intro g
  rw [← h (aT E N r t * g)]
  refine Finset.sum_congr rfl fun j _ => ?_
  show _ * F (aT E N r t * (aT E N r (s * j) * g)) = _
  rw [← mul_assoc, ← mul_assoc, aT_comm]
end PositivityTheory.Rg.Rs.PExpFin
