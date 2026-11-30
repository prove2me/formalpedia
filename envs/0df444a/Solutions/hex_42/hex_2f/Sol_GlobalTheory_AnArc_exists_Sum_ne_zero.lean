-- Prove2me | solution 1 for GlobalTheory.AnArc.exists_Sum_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T16:37:07.919894+00:00
-- url     : https://prove2.me/submissions/570a575b-7886-48e1-9266-abcc6a81700d

import Mathlib
import Definitions.hex_7c.hex_17.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_DegeneratingToriPeriodMapEqBaseOfYEqZero
import Definitions.hex_5d.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CoeffFSumDerivEqFderiv
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Theorems.hex_c1.hex_e1.Thm_GlobalTheory_AnArc_linearIndependent_Sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (hermForm eTwoPi)
open GlobalTheory.AnArc
variable {O : Type} [CommRing O] [StarRing O] (A : AnArc O)
namespace GlobalTheory.AnArc
theorem _root_.solution {j : ℕ} (hj : j ≠ 0) (α : A.X) {th : (Fin A.gB → ℂ) → ℂ} (h : th ≠ 0) {w : ℂ}
    (hs : ∀ z, Summable fun μ => A.term j α th μ (0, z) * eTwoPi (w * A.exponent j α μ)) :
    ∃ v, A.Sum j α th w v ≠ 0 :=
  Function.ne_iff.1 ((A.linearIndependent_Sum hj (fun _ : Unit => α) (fun _ _ _ _ => rfl) (fun _ => th)
    (fun _ => (linearIndependent_unique_iff.2 h).linearIndepOn _) w fun _ => hs).ne_zero ())
end GlobalTheory.AnArc
