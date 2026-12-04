-- Prove2me | solution 1 for MainStatements.Flath2.mul_invFn_mul_cutFn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T16:20:43.19709+00:00
-- url     : https://prove2.me/submissions/04277a8f-fa5f-4d9d-b386-b9a35cb85140

import Mathlib
import Definitions.hex_53.hex_7f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FlatHermitianReps_IrredSt
import Definitions.hex_c8.hex_b2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FlatHermitianReps_ExistsIrreducibleSubrepresentationBis
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.PRep (IsAdmissible)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped InnerProductSpace
noncomputable section
open MainStatements MainStatements.Flath2
namespace MainStatements.Flath2
theorem _root_.solution {ε : ℝ} (hε : 0 < ε) (t : ℝ) : t * invFn ε t * cutFn ε t = cutFn ε t := by
  unfold invFn cutFn clampFn
  rcases le_or_gt t ε with h1 | h1
  · rcases le_or_gt (-ε) t with h2 | h2
    · rw [min_eq_left h1, max_eq_right h2, sub_self, mul_zero]
    · have ht : ε ^ 2 < t ^ 2 := by nlinarith
      have t0 : t ≠ 0 := by linarith
      rw [max_eq_left ht.le, ← mul_div_assoc, ← pow_two, div_self (pow_ne_zero 2 t0), one_mul]
  · have ht : ε ^ 2 < t ^ 2 := by nlinarith
    have t0 : t ≠ 0 := by linarith
    rw [max_eq_left ht.le, ← mul_div_assoc, ← pow_two, div_self (pow_ne_zero 2 t0), one_mul]
end MainStatements.Flath2
