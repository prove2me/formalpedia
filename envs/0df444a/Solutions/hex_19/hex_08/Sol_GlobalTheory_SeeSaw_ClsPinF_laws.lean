-- Prove2me | solution 1 for GlobalTheory.SeeSaw.ClsPinF.laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T03:58:35.965785+00:00
-- url     : https://prove2.me/submissions/61873675-ec52-4f7e-a3f4-93912cedb3ed

import Mathlib
import Definitions.hex_a4.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_StabOrd
import Definitions.hex_6c.hex_af.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_OnFramesRdApply
import Theorems.hex_60.hex_3f.Thm_GlobalTheory_SeeSaw_Comm_onFrames_is
import Theorems.hex_8a.hex_40.Thm_GlobalTheory_SeeSaw_Tup_onFrames_is
import Theorems.hex_9a.hex_fb.Thm_GlobalTheory_SeeSaw_KerX_of_onFrames
import Theorems.hex_a7.hex_f4.Thm_GlobalTheory_SeeSaw_PerX_of_onFrames
import Theorems.hex_d8.hex_9c.Thm_GlobalTheory_SeeSaw_RdX_of_onFrames
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option genSizeOfSpec false
set_option genInjectivity false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.KJInf Formalism.L2.Forms
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SeeSaw
variable {D : D7}
attribute [instance] ClsK.fin
attribute [instance] ClsT.fin
namespace GlobalTheory.SeeSaw
namespace ClsPinF
theorem _root_.solution {c : Comm D} {𝒯 : Type} {t : 𝒯 → Tup c} (hc : c.Is) (ht : ∀ s, (t s).Is) (h : ClsPinF t) :
    ((∀ (c : Comm D) (t : 𝒯 → Tup c), c.Is → (∀ s, (t s).Is) → ClsPinD t → KerX t) → KerX t) ∧
    ((∀ (c : Comm D) (t : 𝒯 → Tup c), c.Is → (∀ s, (t s).Is) → ClsPinD t → PerX t) → PerX t) ∧
    ((∀ (c : Comm D) (t : 𝒯 → Tup c), c.Is → (∀ s, (t s).Is) → ClsPinD t → RdX t) → RdX t) := by
  obtain ⟨N, fr, h⟩ := h
  have h1 := (Comm.onFrames_is N).2 hc
  have h2 := fun s => ((t s).onFrames_is fr).2 (ht s)
  exact ⟨fun H => .of_onFrames fr (H _ _ h1 h2 h), fun H => .of_onFrames fr (H _ _ h1 h2 h), fun H => .of_onFrames fr (H _ _ h1 h2 h)⟩
end ClsPinF
end GlobalTheory.SeeSaw
