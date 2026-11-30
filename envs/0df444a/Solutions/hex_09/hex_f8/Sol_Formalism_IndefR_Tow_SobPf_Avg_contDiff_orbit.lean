-- Prove2me | solution 1 for Formalism.IndefR.Tow.SobPf.Avg.contDiff_orbit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:36:31.722077+00:00
-- url     : https://prove2.me/submissions/9103eaf8-683f-4781-a044-e2c95cdf0c71

import Definitions.hex_f2.hex_94.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_IsUnitDetOfCartan
import Definitions.hex_6d.hex_b9.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_PdsEqIteratedFDeriv
import Theorems.hex_ce.hex_69.Thm_Formalism_IndefR_Tow_OrbStPf_contDiff_orb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult
  MeasureTheory Matrix Filter Topology
open scoped ContDiff ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Tow Formalism.IndefR.Tow.SobPf Formalism.IndefR.Tow.SobPf.Avg
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {G : Matrix (Fin n) (Fin n) ℂ} {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {w : H}
  (p : (Fin n → Fin n → ℂ) → ℂ)
variable {p}
namespace Formalism.IndefR.Tow.SobPf.Avg
theorem _root_.solution (hw : SmoothVec (lieG G) π w) {N : ℕ} {Z : Fin N → Matrix (Fin n) (Fin n) ℂ}
    (hZ : ∀ i, Z i ∈ lieG G) : ContDiff ℝ ∞ fun r => π (oneProd Z r) w :=
  Formalism.IndefR.Tow.OrbStPf.contDiff_orb (ρ := π) (Lie := lieG G) Z hZ hw 0
end Formalism.IndefR.Tow.SobPf.Avg
