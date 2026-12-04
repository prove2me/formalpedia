-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.hasExponent_one_of_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:41:10.327821+00:00
-- url     : https://prove2.me/submissions/81f5e8c9-2f58-46de-b8ae-0b1bbaea6ea6

import Mathlib
import Definitions.hex_13.hex_6b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzMatchCut
import Definitions.hex_4c.hex_df.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsUniformizerValuation
import Definitions.hex_b0.hex_a7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalChi
import Theorems.hex_10.hex_93.Thm_DiscreteGroups_sglob_DzType_residue_eq_iff_valuation_lt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.LocLanglands GlobalTheory.SmGL GlobalTheory.SplitWeil
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace DiscreteGroups.sglob.DzType
theorem _root_.solution {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (ζ : kˣ →* ℂˣ) (ζb : 𝓀[k]ˣ →* ℂˣ)
    (hcompat : ∀ x : 𝒪[k]ˣ, ζ (Units.map (algebraMap 𝒪[k] k : 𝒪[k] →* k) x) =
      ζb (Units.map (IsLocalRing.residue 𝒪[k] : 𝒪[k] →* 𝓀[k]) x)) (hne : ζb ≠ 1) : HasExponent ζ 1 := by
  have hv := Valuation.integer.integers (valuation k)
  refine ⟨fun x hx => ?_, fun b hb => ?_⟩
  · let a : 𝒪[k] := ⟨x, (Valuation.mem_integer_iff _ _).2 hx.1.le⟩
    have ha : IsUnit a := hv.isUnit_iff_valuation_eq_one.2 hx.1
    have e : Units.map (algebraMap 𝒪[k] k : 𝒪[k] →* k) ha.unit = x := Units.ext rfl
    have e' : Units.map (IsLocalRing.residue 𝒪[k] : 𝒪[k] →* 𝓀[k]) ha.unit = 1 := by
      refine Units.ext ?_
      show IsLocalRing.residue 𝒪[k] a = 1
      rw [← map_one (IsLocalRing.residue 𝒪[k]), residue_eq_iff_valuation_lt]
      have h2 := hx.2
      rw [pow_one] at h2
      exact lt_of_le_of_lt h2 uniformizer_lt_one
    rw [← e, hcompat, e', map_one]
  · obtain rfl : b = 0 := by omega
    obtain ⟨z, hz⟩ : ∃ z, ζb z ≠ 1 := by
      by_contra h
      exact hne (MonoidHom.ext fun z => not_not.1 (not_exists.1 h z))
    obtain ⟨a, ha⟩ := IsLocalRing.residue_surjective (z : 𝓀[k])
    have hau : IsUnit a := (IsLocalRing.residue_ne_zero_iff_isUnit a).1 (ha ▸ z.ne_zero)
    have h1 : valuation k ((Units.map (algebraMap 𝒪[k] k : 𝒪[k] →* k) hau.unit : kˣ) : k) = 1 :=
      hv.isUnit_iff_valuation_eq_one.1 hau
    refine ⟨_, ⟨h1, ?_⟩, ?_⟩
    · rw [pow_zero]
      exact (Valuation.map_sub _ _ _).trans (by rw [h1, map_one, max_self])
    · rw [hcompat]
      have : Units.map (IsLocalRing.residue 𝒪[k] : 𝒪[k] →* 𝓀[k]) hau.unit = z := Units.ext ha
      rwa [this]
end DiscreteGroups.sglob.DzType
