-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.IsPairClass.add_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:22:34.370247+00:00
-- url     : https://prove2.me/submissions/f4a94da2-d523-4f9e-b75f-75871e279764

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_3e.hex_fe.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairA
import Definitions.hex_65.hex_06.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p K L}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
namespace IsPairClass
theorem _root_.solution {a : (kbarT p K).V} {χ ψ : charGrp (GK p K)}
    {c c' : Br p K} (h : IsPairClass p K a χ c) (h' : IsPairClass p K a ψ c') :
    IsPairClass p K a (χ + ψ) (c + c') := by
  obtain ⟨t, m, z, hz, ht, htχ, hm, hzv, rfl⟩ := h
  obtain ⟨t', m', z', hz', ht', htχ', hm', hzv', rfl⟩ := h'
  refine ⟨t + t', m + m', z + z', Cx.d_add_eq_zero hz hz', ht.add ht', fun g => ?_, fun g => ?_, fun g => ?_, rfl⟩
  · show (QuotientAddGroup.mk (t g + t' g) : QZ) = χ.1 (Additive.ofMul g) + ψ.1 (Additive.ofMul g)
    rw [QuotientAddGroup.mk_add, htχ, htχ']
  · show ((m g + m' g : ℤ) : ℚ) = (t (g 0) + t' (g 0)) + (t (g 1) + t' (g 1)) - (t (g 0 * g 1) + t' (g 0 * g 1))
    rw [Int.cast_add, hm, hm']; ring
  · show z.1 g + z'.1 g = (m g + m' g) • a
    rw [hzv, hzv', add_smul]
end IsPairClass
end ReciprocityTheory.DiscreteGroups.LocalClassField
