-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.AdB.card_FF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T13:57:24.402274+00:00
-- url     : https://prove2.me/submissions/9eaa5df1-847f-4f0f-b9a1-b305c1462756

import Definitions.hex_77.hex_09.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfRestriction
import Definitions.hex_66.hex_4c.Def_Formalism_SharpRestriction_LevelLetterCocycles_EvaluationAtUniformizerPower
import Definitions.hex_cd.hex_fe.Def_Formalism_SharpRestriction_LevelLetterCocycles_DualLemmaOfDeterminant
import Definitions.hex_65.hex_b2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvOZeroHigh
import Definitions.hex_4c.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMultVNonneg
import Definitions.hex_de.hex_6d.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_FilDimOf
import Definitions.hex_7a.hex_aa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingClausesAtUniformizer
import Theorems.hex_3d.hex_2f.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_AdB_toLL__inj_5241f0b8e71e
import Theorems.hex_84.hex_0f.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_AdB_mem_FF
import Theorems.hex_47.hex_9e.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_AdB_clear__167a3ce06793
import Theorems.hex_ef.hex_a3.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_AdB_mem_of_smul__95b04d98500e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical Module Submodule
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.AdB
variable {O LL : Type*} [CommRing O] [IsDomain O] [Field LL] [Algebra O LL] [IsFractionRing O LL]
variable {ι : Type*} [Fintype ι]
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.AdB
theorem _root_.solution (G : Submodule LL (ι → LL)) (b' : Basis ι O (ι → O))
    (h : FF G = span O (b' '' {i | b' i ∈ FF G})) :
    finrank LL G = (Finset.univ.filter fun i => b' i ∈ FF (O := O) G).card := by
  let g : (Finset.univ.filter fun i => b' i ∈ FF (O := O) G) → (ι → LL) := fun j => toLLι (b' j)
  have hliO : LinearIndependent O g := by
    have h1 := b'.linearIndependent.comp (fun j : (Finset.univ.filter fun i => b' i ∈ FF (O := O) G) => (j : ι))
      Subtype.val_injective
    have h2 := h1.map' (toLLι (O := O) (LL := LL) (ι := ι)) (LinearMap.ker_eq_bot.2 toLLι_inj)
    exact h2
  have hli : LinearIndependent LL g := (LinearIndependent.iff_fractionRing O LL).1 hliO
  have hspan : span LL (Set.range g) = G := by
    apply le_antisymm
    · rw [span_le]
      rintro _ ⟨j, rfl⟩
      exact (Finset.mem_filter.1 j.2).2
    · intro y hy
      obtain ⟨a, z, ha, hz⟩ := clearι (O := O) y
      have hzF : z ∈ FF G := by
        rw [mem_FF, hz]; exact (G.restrictScalars O).smul_mem a hy
      rw [h] at hzF
      have h2 : toLLι (LL := LL) z ∈ span O (toLLι (LL := LL) '' (b' '' {i | b' i ∈ FF G})) := by
        rw [← Submodule.map_span]; exact mem_map_of_mem hzF
      have h3 : toLLι (LL := LL) '' (b' '' {i | b' i ∈ FF G}) ⊆ Set.range g := by
        rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
        exact ⟨⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩, rfl⟩
      have h4 : a • y ∈ span LL (Set.range g) := by
        rw [← hz]; exact span_le_restrictScalars O LL _ (span_mono h3 h2)
      exact mem_of_smulι _ ha h4
  calc finrank LL G = finrank LL (span LL (Set.range g)) := by rw [hspan]
    _ = Fintype.card _ := finrank_span_eq_card hli
    _ = _ := Fintype.card_coe _
end Formalism.MainNotions.RamifiedCoefficientChains.S9.AdB
