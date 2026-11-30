-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.TW.j_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:21:00.766057+00:00
-- url     : https://prove2.me/submissions/c0d7b2c4-5ffa-4162-b1ec-0f181181ced9

import Definitions.hex_2b.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRTWNeAlgSt
import Definitions.hex_aa.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IrreducibleCapelliModules
import Definitions.hex_5a.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreKLExistsOfAlg
import Definitions.hex_31.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRTWNeAlg
import Theorems.hex_bd.hex_dc.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_TW_cap_map
import Theorems.hex_3d.hex_8b.Thm_Formalism_FourierDecayAlt_P_B1_core
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_1c.hex_c0.Thm_Formalism_FourierDecayAlt_P_StrictBoxOrder_core
import Theorems.hex_81.hex_b8.Thm_Formalism_FourierDecayAlt_P_branching_decomposition
import Theorems.hex_92.hex_0d.Thm_Formalism_FourierDecayAlt_P_capelli_independence
import Theorems.hex_92.hex_b5.Thm_Formalism_FourierDecayAlt_P_capelli_stabilizer
import Theorems.hex_d0.hex_ef.Thm_Formalism_FourierDecayAlt_P_irreducible_capelli_modules
import Theorems.hex_40.hex_a6.Thm_Formalism_FourierDecayAlt_P_submodule_relations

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
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.TW
end
end

set_option autoImplicit false
open Matrix Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.TW
open Formalism.REAL Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P
variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup V'] [Module ℂ V']
  [FiniteDimensional ℂ V']
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.TW
theorem _root_.solution (n : ℕ) (E : Fin (n + 1) → Fin (n + 1) → Module.End ℂ V) (E' : Fin (n + 1) → Fin (n + 1) → Module.End ℂ V')
    (β' : ℂ) (L' : Fin (n + 1) → ℤ) (M' : Fin n → ℤ) (hE' : Hyp E' β' L') (hM' : Box L' M')
    (J : V' →ₗ[ℂ] V) (hJ0 : J ≠ 0) (hJ : ∀ a b v, J (subA E' a b v) = subA E a b (J v))
    (hJr : ∀ v, J v ∈ CapSp (subA E) (shf β' M')) (x : V') (hx : x ∈ CapSp (subA E') (shf β' M')) (hx0 : x ≠ 0) :
    J x ≠ 0 := by
  intro hJx
  obtain ⟨hsGl', -⟩ := Formalism.FourierDecayAlt.P.submodule_relations (Module.End ℂ V') n E' hE'.gl
  have hstabC := (Formalism.FourierDecayAlt.P.capelli_stabilizer V' n (subA E') (shf β' M') hsGl').1

  have hstabK : Stab (subA E') (LinearMap.ker J ⊓ CapSp (subA E') (shf β' M')) := by
    intro a b w hw
    rw [Submodule.mem_inf, LinearMap.mem_ker] at hw ⊢
    exact ⟨by rw [hJ, hw.1, map_zero], hstabC a b w hw.2⟩
  rcases Formalism.FourierDecayAlt.P.irreducible_capelli_modules V' n E' β' L' hE' M' hM' _ inf_le_right hstabK with h | h
  · have hxK : x ∈ LinearMap.ker J ⊓ CapSp (subA E') (shf β' M') := ⟨hJx, hx⟩
    rw [h] at hxK
    exact hx0 ((Submodule.mem_bot ℂ).mp hxK)
  ·
    apply hJ0
    have hanti : ∀ M'' : Fin n → ℤ, Box L' M'' → StrictAnti M'' := fun M'' hB => strictAnti_of_box_of_strictAnti hE'.anti hB
    have hpiece : ∀ M'' : Fin n → ℤ, Box L' M'' → CapSp (subA E') (shf β' M'') ≤ LinearMap.ker J := by
      intro M'' hB w hw
      rw [LinearMap.mem_ker]
      by_cases hMM : M'' = M'
      · subst hMM
        have hwK : w ∈ LinearMap.ker J ⊓ CapSp (subA E') (shf β' M'') := by rw [h]; exact hw
        exact hwK.1
      · have h1 : J w ∈ CapSp (subA E) (shf β' M'') := cap_map J hJ _ w hw
        have hdisj : Disjoint (CapSp (subA E) (shf β' M'')) (CapSp (subA E) (shf β' M')) :=
          (Formalism.FourierDecayAlt.P.capelli_independence V n (subA E) β').pairwiseDisjoint
            (i := ⟨M'', hanti M'' hB⟩) (j := ⟨M', hanti M' hM'⟩) (fun he => hMM (congrArg Subtype.val he))
        exact Submodule.disjoint_def.mp hdisj _ h1 (hJr w)
    have htop := (Formalism.FourierDecayAlt.P.branching_decomposition V' n E' β' L' hE').2
    have hle : (⨆ (M'' : Fin n → ℤ) (_ : Box L' M''), CapSp (subA E') (shf β' M'')) ≤ LinearMap.ker J :=
      iSup₂_le hpiece
    rw [htop, top_le_iff, LinearMap.ker_eq_top] at hle
    exact hle
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.TW
