-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_aeval_rename_blockRatio_ce1249f6f2f0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:45:59.451563+00:00
-- url     : https://prove2.me/submissions/1c61ec67-4907-4f0c-b675-826880a98848

import Mathlib
import Definitions.hex_1e.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisTail
import Definitions.hex_97.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerFurther
import Definitions.hex_cb.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemChartRingBlockVecIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver chartRingOver mConeMapOver)
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution {S : Type} [CommRing S] {K : Type} {ι : K → Type} {L : Type} [Field L]
    [Algebra S L] (z : (Σ k, ι k) → L) (k₀ : K) (c : ∀ k, ι k) (P : MvPolynomial (Σ _ : Unit, ι k₀) S) :
    aeval (fun p => z p / z ⟨p.1, c p.1⟩)
        (rename (fun v : (Σ _ : Unit, ι k₀) => (⟨k₀, v.2⟩ : Σ k, ι k)) P) =
      aeval (fun v : (Σ _ : Unit, ι k₀) => z ⟨k₀, v.2⟩ / z ⟨k₀, c k₀⟩) P := by
  rw [aeval_rename]
  rfl
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
