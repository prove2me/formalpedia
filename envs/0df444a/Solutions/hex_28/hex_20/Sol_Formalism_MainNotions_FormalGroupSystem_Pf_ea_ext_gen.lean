-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.ea_ext_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:56:11.856231+00:00
-- url     : https://prove2.me/submissions/37abe03d-6347-4238-8ed8-93e62c02cc7d

import Definitions.hex_51.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_AuxUOfFirstTheoremPlaceBound
import Definitions.hex_2b.hex_f9.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EntryAOneParity
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution {Kc : Type} [Field Kc] (Oc : Subring Kc) (hval : ∀ x : Kc, x ∈ Oc ∨ x⁻¹ ∈ Oc) (K' : Type)
    [Field K'] [Algebra Kc K'] :
    ∃ R' : Subring K', (∀ x : K', x ∈ R' ∨ x⁻¹ ∈ R') ∧ ∀ x : Kc, algebraMap Kc K' x ∈ R' ↔ x ∈ Oc := by
  let V : ValuationSubring Kc := ⟨Oc, hval⟩
  obtain ⟨B, hle, hloc⟩ := LocalSubring.exists_le_valuationSubring (V.toLocalSubring.map (algebraMap Kc K'))
  refine ⟨B.toSubring, B.mem_or_inv_mem, fun x => ⟨fun hx => ?_, fun hx => hle ⟨x, hx, rfl⟩⟩⟩
  rcases hval x with h | h
  · exact h
  · by_cases hx0 : x = 0
    · rw [hx0]; exact Oc.zero_mem
    let a : (V.toLocalSubring.map (algebraMap Kc K')).toSubring := ⟨algebraMap Kc K' x⁻¹, ⟨x⁻¹, h, rfl⟩⟩
    have hu : IsUnit (Subring.inclusion hle a) := by
      refine IsUnit.of_mul_eq_one (⟨algebraMap Kc K' x, hx⟩ : B.toLocalSubring.toSubring) (Subtype.ext ?_)
      show algebraMap Kc K' x⁻¹ * algebraMap Kc K' x = 1
      rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
    have hua : IsUnit a := hloc.map_nonunit a hu
    obtain ⟨b, hb⟩ := hua.exists_right_inv
    obtain ⟨y, hy, hyb⟩ := b.2
    have h1 : algebraMap Kc K' x⁻¹ * algebraMap Kc K' y = 1 := by
      have := congrArg Subtype.val hb
      rw [hyb]
      exact this
    rw [← map_mul, ← map_one (algebraMap Kc K')] at h1
    have h2 := (algebraMap Kc K').injective h1
    have h3 : y = x := by
      field_simp at h2
      exact h2
    rw [← h3]
    exact hy
end Formalism.MainNotions.FormalGroupSystem.Pf
