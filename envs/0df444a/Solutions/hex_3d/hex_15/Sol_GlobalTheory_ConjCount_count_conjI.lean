-- Prove2me | solution 1 for GlobalTheory.ConjCount.count_conjI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:52:42.989056+00:00
-- url     : https://prove2.me/submissions/d3267047-677c-4cec-a688-1813468e07f0

import Mathlib
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_40.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllipticMapUniformizationLine
import Theorems.hex_87.hex_09.Thm_GlobalTheory_ConjCount_count_extended
import Theorems.hex_ed.hex_e3.Thm_GlobalTheory_ConjCount_conjO_bijective
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UnrEuler Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors
open Formalism.L2.Host (aboveF)
open GlobalTheory GlobalTheory.ConjCount
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.ConjCount
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (𝔠 : FractionalIdeal (𝓞 E)⁰ E), 𝔠 ≠ 0 → ∀ w : HeightOneSpectrum (𝓞 E), ∃ w' : HeightOneSpectrum (𝓞 E), w'.under (𝓞 F) = w.under (𝓞 F) ∧ FractionalIdeal.count E w (conjI σ 𝔠) = FractionalIdeal.count E w' 𝔠 := by
  intro F E _ _ _ _ _ σ 𝔠 h𝔠 w
  have hb := conjO_bijective σ
  have hm : (w.asIdeal.comap (conjO σ)).map (conjO σ) = w.asIdeal := Ideal.map_comap_of_surjective _ hb.2 _
  let w' : HeightOneSpectrum (𝓞 E) := ⟨w.asIdeal.comap (conjO σ), w.isPrime.comap _, fun h => w.ne_bot (by
    rw [← hm, h, Ideal.map_bot])⟩
  refine ⟨w', ?_, ?_⟩
  · apply HeightOneSpectrum.ext
    ext x
    have hx : conjO σ (algebraMap (𝓞 F) (𝓞 E) x) = algebraMap (𝓞 F) (𝓞 E) x := by
      apply RingOfIntegers.ext
      exact σ.commutes (x : F)
    change conjO σ (algebraMap (𝓞 F) (𝓞 E) x) ∈ w.asIdeal ↔ algebraMap (𝓞 F) (𝓞 E) x ∈ w.asIdeal
    rw [hx]
  · exact count_extended hb (conjO_le σ) w w' hm h𝔠
end GlobalTheory.ConjCount
