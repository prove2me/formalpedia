-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.TW.word_nonvanishing_algebraic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T17:13:45.947854+00:00
-- url     : https://prove2.me/submissions/b0d22bb3-ae47-47f6-ba38-c8582d5c0931

import Definitions.hex_2b.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRTWNeAlgSt
import Definitions.hex_aa.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IrreducibleCapelliModules
import Definitions.hex_5a.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreKLExistsOfAlg
import Definitions.hex_31.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRTWNeAlg
import Theorems.hex_36.hex_25.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_TW_j_inj
import Theorems.hex_22.hex_d5.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_TW_core
import Theorems.hex_3d.hex_8b.Thm_Formalism_FourierDecayAlt_P_B1_core
import Theorems.hex_fe.hex_e6.Thm_Formalism_FourierDecayAlt_P_BranchingSystems_sdec_shf
import Theorems.hex_64.hex_b4.Thm_Formalism_FourierDecayAlt_P_HighestWeightPolynomials_sdec_shf
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_1c.hex_c0.Thm_Formalism_FourierDecayAlt_P_StrictBoxOrder_core
import Theorems.hex_09.hex_3b.Thm_Formalism_FourierDecayAlt_P_StrictBoxOrder_sdec_shf
import Theorems.hex_81.hex_b8.Thm_Formalism_FourierDecayAlt_P_branching_decomposition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Matrix Finset
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.TW
open Formalism.REAL Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P
section lemmas
variable {V : Type} [AddCommGroup V] [Module ℂ V]
end lemmas
section inj
variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup V'] [Module ℂ V']
  [FiniteDimensional ℂ V']
private theorem strictAnti_of_box_of_strictAnti {n : ℕ} {L : Fin (n + 1) → ℤ} {M : Fin n → ℤ} (hL : StrictAnti L) (h : Box L M) :
    StrictAnti M := by
  intro j k hjk
  have h1 := (h k).2
  have h2 := (h j).1
  have h3 : L k.castSucc ≤ L j.succ := hL.antitone (by
    rw [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ]
    exact hjk)
  omega
end inj
section core
variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup V'] [Module ℂ V']
  [FiniteDimensional ℂ V']
end core
private theorem ne_of_box_of_box_update_succ {n : ℕ} {L : Fin (n + 1) → ℤ} {M : Fin n → ℤ} (hL : StrictAnti L) (i : Fin n)
    (h1 : Box L M) (h2 : Box L (Function.update M i (M i + 1))) (j : Fin (n + 1)) : M i ≠ L j := by
  have ha := (h1 i).1
  have hb := (h2 i).2
  rw [Function.update_self] at hb
  intro hj
  rcases le_or_gt j i.castSucc with hji | hji
  · have := hL.antitone hji
    omega
  · have := hL.antitone (Fin.castSucc_lt_iff_succ_le.mp hji)
    omega
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.TW
end
end

set_option autoImplicit false
open Matrix Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.TW
open Formalism.REAL Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.TW
theorem _root_.solution : TWNeAlg := by
  intro V V' _ _ _ _ _ _ n E E' β β' L L' M M' i hE hE' hB hB' hBu hBu' hshf J hJ0 hJ hJr
  set p := shf β (Function.update M i (M i + 1)) with hpdef
  have hpm : shf β M = Function.update p i (p i - 1) := by
    funext j
    by_cases h : j = i
    · subst h
      simp only [hpdef, shf, Function.update_self]
      push_cast
      ring
    · simp only [hpdef, shf, Function.update_of_ne h]
  have hp' : p = shf β' (Function.update M' i (M' i + 1)) := by
    funext j
    have hj := congrFun hshf j
    simp only [shf] at hj
    by_cases h : j = i
    · subst h
      simp only [hpdef, shf, Function.update_self]
      push_cast
      linear_combination hj
    · simp only [hpdef, shf, Function.update_of_ne h]
      exact hj
  have hm : SDec (shf β M) := Formalism.FourierDecayAlt.P.HighestWeightPolynomials.sdec_shf β (strictAnti_of_box_of_strictAnti hE.anti hB)
  have hp : SDec p := Formalism.FourierDecayAlt.P.HighestWeightPolynomials.sdec_shf β (strictAnti_of_box_of_strictAnti hE.anti hBu)

  have hpi : p i - 1 = β + (M i : ℂ) := by
    simp only [hpdef, shf, Function.update_self]
    push_cast
    ring
  have hpi' : p i - 1 = β' + (M' i : ℂ) := by
    rw [hpi]
    simpa [shf] using congrFun hshf i
  have hl : ∀ j, p i - 1 ≠ shf β L j := by
    intro j h
    rw [hpi] at h
    simp only [shf, add_right_inj, Int.cast_inj] at h
    exact ne_of_box_of_box_update_succ hE.anti i hB hBu j h
  have hl' : ∀ j, p i - 1 ≠ shf β' L' j := by
    intro j h
    rw [hpi'] at h
    simp only [shf, add_right_inj, Int.cast_inj] at h
    exact ne_of_box_of_box_update_succ hE'.anti i hB' hBu' j h
  have hne : CapSp (subA E) p ≠ ⊥ := (Formalism.FourierDecayAlt.P.branching_decomposition V n E β L hE).1 _ hBu
  have hne' : CapSp (subA E') p ≠ ⊥ := by
    rw [hp']
    exact (Formalism.FourierDecayAlt.P.branching_decomposition V' n E' β' L' hE').1 _ hBu'
  have hinj : ∀ x ∈ CapSp (subA E') (shf β M), x ≠ 0 → J x ≠ 0 := by
    intro x hx hx0
    refine j_inj n E E' β' L' M' hE' hB' J hJ0 hJ (fun w => ?_) x ?_ hx0
    · rw [← hshf]
      exact hJr w
    · rw [← hshf]
      exact hx
  exact core n E E' (shf β L) (shf β' L') hE.gl hE.irr hE.cap hE'.gl hE'.cap (shf β M) p i hm hp hpm hl hl'
    hne hne' J hJ hJr hinj
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.TW
