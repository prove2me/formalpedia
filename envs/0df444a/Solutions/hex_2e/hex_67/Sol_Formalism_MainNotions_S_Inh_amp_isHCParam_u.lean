-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.amp_isHCParam_u
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:44:35.66372+00:00
-- url     : https://prove2.me/submissions/fe4a67f2-8f7e-4d7c-a0da-ad163d521329

import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
noncomputable section
namespace Formalism.MainNotions.S.Inh
section
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB
private theorem strictAnti_of_succ_lt' (n : ℕ) (f : Fin n → ℝ)
    (hf : ∀ (i : ℕ) (h : i + 1 < n), f ⟨i + 1, h⟩ < f ⟨i, by omega⟩) : StrictAnti f := by
  intro a b hab
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  have hab' : a < b := hab
  clear hab
  induction b with
  | zero => omega
  | succ b ih =>
    rcases (show a < b ∨ a = b by omega) with h | h
    · exact lt_trans (hf b hb) (ih (by omega) h)
    · have e : (⟨a, ha⟩ : Fin n) = ⟨b, by omega⟩ := Fin.ext h
      rw [e]
      exact hf b hb
end
end Formalism.MainNotions.S.Inh
end
end

set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (R : Ranks) (P : HCParam R) : IsHCParam (fun i => ((P.u i : ℚ) : ℝ)) := by
  refine ⟨strictAnti_of_succ_lt' R.k _ (fun i hi => ?_), fun a => ?_⟩
  · have key : P.u ⟨i + 1, hi⟩ < P.u ⟨i, by omega⟩ :=
      lt_trans (P.v_gt_u ⟨i, by omega⟩) (P.u_gt_v ⟨i, by omega⟩)
    exact_mod_cast key
  · obtain ⟨q, hq⟩ := R.k_even
    obtain ⟨z, hz⟩ := P.u_half a
    refine ⟨z - q + 1, ?_⟩
    have hk : (R.k : ℝ) = (q : ℝ) + q := by exact_mod_cast hq
    have hu : ((P.u a : ℚ) : ℝ) = (z : ℝ) + 1 / 2 := by rw [hz]; push_cast; ring
    push_cast
    linarith [hu, hk]
end Formalism.MainNotions.S.Inh
