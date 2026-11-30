-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.ringDataObjects.deltaBc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T22:45:27.496516+00:00
-- url     : https://prove2.me/submissions/9d87beba-f21e-4426-8c62-72a7b7d8ccd7

import Definitions.hex_53.hex_e4.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_ChainFromPrimitiveData
import Definitions.hex_ae.hex_66.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_RingObjectsExist
import Definitions.hex_e2.hex_9c.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_DeltaRing
import Definitions.hex_df.hex_b4.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_DensityPointOfCornerSimple
import Definitions.hex_9e.hex_d8.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_Density
import Definitions.hex_5d.hex_1d.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_CornerSimple
import Definitions.hex_eb.hex_8c.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_MemCcIdealIffForall
import Definitions.hex_9a.hex_a8.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_LengthKerOfDetEqZero
import Definitions.hex_6c.hex_5d.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_AbsIrrOfSpan
import Theorems.hex_50.hex_8b.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_deltaO_eq
import Theorems.hex_8c.hex_45.Thm_Formalism_NG_IdempotentNormalFormsLenFacts_length_quot_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.ringDataObjects
open Formalism.NG Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities Formalism.RepresentationBoundsCohomology.BR
namespace Formalism.RepresentationBoundsCohomology.ringDataObjects
theorem _root_.solution : StatDeltaBc := by
  intro O O' _ _ _ _ _ _ _ e he
  refine ⟨?_, fun ℓ => ?_⟩
  · intro X d G _ _ _ t bl T r π χ₁ ε g₀ eB e₁ s D' hD'
    have h1 : D'.δO = algebraMap O O'
        (∏ i ∈ Finset.Ioo 0 t, ((χ₁ g₀ : O) - (χ₁ g₀ : O) * (((ε g₀)⁻¹ ^ i : Oˣ) : O))) := by
      rw [deltaO_eq hD', map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [bcChar]
    exact ⟨h1, by rw [h1, he]⟩
  · rw [Formalism.NG.IdempotentNormalFormsLenFacts.length_quot_span, Formalism.NG.IdempotentNormalFormsLenFacts.length_quot_span, ← he, map_natCast (algebraMap O O')]
end Formalism.RepresentationBoundsCohomology.ringDataObjects
