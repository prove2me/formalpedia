-- Prove2me | solution 1 for Formalism.MainNotions.FrameBoundFromBesselTorus.OrbInt_trD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:13:52.106401+00:00
-- url     : https://prove2.me/submissions/04d07b14-de99-4b77-a299-f83c978d2960

import Definitions.hex_62.hex_12.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StarVecMulDM
import Definitions.hex_ee.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SpanMemOfImage
import Theorems.hex_3b.hex_69.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_phiE_coe
import Theorems.hex_20.hex_12.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_besselIntg_trD
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
noncomputable section
set_option linter.unusedVariables false
open Formalism Formalism.MainNotions Formalism.MainNotions.FrameBoundFromBesselTorus
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates
variable {k r : ℕ} {κ τ : ℝ}
namespace Formalism.MainNotions.FrameBoundFromBesselTorus
theorem _root_.solution (hκ : 0 < κ) (hτ : 0 < τ) (L : LocBessel k r) (κN₁ : ENNReal)
    (hz : inWb k r ((τ : ℂ) • L.z) ∧ 0 < Tz k r ((τ : ℂ) • L.z))
    (hz' : inWb k r ((τ : ℂ) • L.z') ∧ 0 < Tz k r ((τ : ℂ) • L.z'))
    (hπ : IsHCTypeW k r ((τ : ℂ) • L.z) L.u (fun x => L.π (cjI k r κ τ x)))
    (hπ' : IsHCTypeW k r ((τ : ℂ) • L.z') L.u' (fun x => L.π' (cjI k r κ τ x)))
    (hμW : IsHaarOn (UWset k r ((τ : ℂ) • L.z)) (L.μW.map (cjT k r κ τ)) ∧ L.μW.map (cjT k r κ τ) Set.univ = 1)
    (hμW' : IsHaarOn (UWset k r ((τ : ℂ) • L.z')) (L.μW'.map (cjT k r κ τ)) ∧
      L.μW'.map (cjT k r κ τ) Set.univ = 1)
    (F : Mx k r → (L.Wq →L[ℂ] L.Wp)) (g : Mx k r) (s : ENNReal) (ν : Measure (PairSp k r)) :
    OrbInt (trD L κ τ κN₁ hz hz' hπ hπ' hμW hμW') F (cj k r κ τ g) (s • ν.map (phiP k r κ τ)) =
      (s.toReal : ℂ) • OrbInt L (fun x => F (cj k r κ τ x)) g ν := by
  unfold OrbInt
  rw [integral_smul_measure, ← phiE_coe hκ hτ, integral_map_equiv, Complex.coe_smul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  exact besselIntg_trD hκ hτ L _ hz hz' hπ hπ' hμW hμW' F g p
end Formalism.MainNotions.FrameBoundFromBesselTorus
