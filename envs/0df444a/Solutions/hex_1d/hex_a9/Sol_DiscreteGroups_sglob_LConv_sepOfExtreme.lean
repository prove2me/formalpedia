-- Prove2me | solution 1 for DiscreteGroups.sglob.LConv.sepOfExtreme
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:13:41.043448+00:00
-- url     : https://prove2.me/submissions/936be714-1d3a-4312-b120-0eb7c832ee92

import Mathlib
import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_74.hex_5e.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvSepT
import Definitions.hex_c0.hex_7d.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvSep
import Theorems.hex_e3.hex_79.Thm_DiscreteGroups_sglob_LConv_Wf_left
import Theorems.hex_f9.hex_98.Thm_DiscreteGroups_sglob_LConv_exists_countable_span
import Theorems.hex_ba.hex_6c.Thm_DiscreteGroups_sglob_LConv_exists_fix
import Theorems.hex_59.hex_f9.Thm_DiscreteGroups_sglob_LConv_exists_pos_isInvIntegral
import Theorems.hex_b2.hex_be.Thm_DiscreteGroups_sglob_LConv_formI_self_ne_zero
import Theorems.hex_ed.hex_b1.Thm_DiscreteGroups_sglob_LConv_isInvForm_formI
import Theorems.hex_6f.hex_e1.Thm_DiscreteGroups_sglob_LConv_isIrreducible_tau
import Theorems.hex_b5.hex_1b.Thm_DiscreteGroups_sglob_LConv_isSmooth_rhoW
import Theorems.hex_9d.hex_a3.Thm_DiscreteGroups_sglob_LConv_isSmooth_tau
import Theorems.hex_f8.hex_5d.Thm_DiscreteGroups_sglob_LConv_repr
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.LocLanglands GlobalTheory.Whittaker Topology
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv
namespace DiscreteGroups.sglob.LConv
theorem _root_.solution : SepOfExtreme := by
  intro hEx hIrr hUA k _ _ _ _ _ m
  obtain ⟨I, hI1, hI2, hI3⟩ := exists_pos_isInvIntegral k m
  have hI : PosInt I := ⟨hI1, hI2, hI3⟩
  refine ⟨I, hI1, fun ψ hψ f hf hsep => ?_⟩
  by_contra hf0
  let x₀ : WT (m := m) ψ := ⟨f, hf⟩
  have hx₀ : x₀ ≠ 0 := fun h => hf0 (congrArg Subtype.val h)
  obtain ⟨B, hBext, hBf⟩ := hEx _ _ (rhoW ψ) exists_countable_span (formI ψ I) (isInvForm_formI hI) x₀
    (formI_self_ne_zero hI hx₀)
  have hB := hBext.1
  have hZ := hIrr _ _ (rhoW ψ) isSmooth_rhoW exists_fix (fun K hKo hKc => hUA k m K hKo hKc) B hBext
  let τ : IrrRep (GL (Fin m) k) :=
    ⟨WSp hψ hI hB, tauRep hψ hI hB, isSmooth_tau hψ hI hB, isIrreducible_tau hψ hI hB hZ hBf⟩
  let l : Module.Dual ℂ τ.V := (LinearMap.proj (1 : GL (Fin m) k)).comp (WSp hψ hI hB).subtype
  have hl : IsFunctional ψ⁻¹ τ.ρ l := fun u hu w => by
    obtain ⟨y, hy⟩ := w.2
    show (w : GL (Fin m) k → ℂ) (1 * u) = _ * (w : GL (Fin m) k → ℂ) 1
    have h1 := Wf_left hψ hI hB y hu 1
    rw [mul_one] at h1
    rw [one_mul, ← hy, h1]
  have h0 := hsep τ l hl (Phi hψ hI hB x₀)
  have e : (fun g => f g * l (τ.ρ g (Phi hψ hI hB x₀))) =
      fun g => (x₀ : GL (Fin m) k → ℂ) g * Wf ψ hψ I B x₀ g := funext fun g => by
    show f g * Wf ψ hψ I B x₀ (1 * g) = f g * Wf ψ hψ I B x₀ g
    rw [one_mul]
  apply hBf
  rw [← repr hψ hI hB x₀ x₀, ← e]
  exact h0
end DiscreteGroups.sglob.LConv
