-- Prove2me | solution 1 for GroundTheory.Global.RationalSymbol.residueEmbedding_localSymbol_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:31:02.768681+00:00
-- url     : https://prove2.me/submissions/c9521db6-4ea2-4a8f-a8f9-b407f3f77d1d

import Mathlib
import Definitions.hex_8e.hex_e1.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeFiniteLocalNormLeKerLocalSymbol
import Definitions.hex_8d.hex_5a.Def_GroundTheory_LocalFields_ExplicitQp
import Definitions.hex_3d.hex_07.Def_GroundTheory_LocalFields_LocalArtinTransport
import Definitions.hex_29.hex_71.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalLocal
import Theorems.hex_d1.hex_c0.Thm_GroundTheory_Global_algebraMap_localSymbol_apply
import Theorems.hex_6f.hex_c2.Thm_GroundTheory_Global_normResidueSymbol_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField
noncomputable section
open GroundTheory.Global.RationalSymbol
variable (v : HeightOneSpectrum (𝓞 ℚ))
open SemiLocal
variable (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L] [IsMulCommutative (L ≃ₐ[ℚ] L)]
namespace GroundTheory.Global.RationalSymbol
theorem _root_.solution (w : PlacesOver L v) (x : (v.adicCompletion ℚ)ˣ)
    {τ : AlgebraicClosure (v.adicCompletion ℚ) ≃ₐ[v.adicCompletion ℚ]
      AlgebraicClosure (v.adicCompletion ℚ)}
    (hτ : (τ : TopologicalAbelianization (AlgebraicClosure (v.adicCompletion ℚ) ≃ₐ[v.adicCompletion ℚ]
      AlgebraicClosure (v.adicCompletion ℚ))) =
        LocalField.localReciprocityLimit (v.adicCompletion ℚ) (AlgebraicClosure (v.adicCompletion ℚ)) x)
    (l : L) :
    residueEmbedding (v.adicCompletion ℚ) (w.1.adicCompletion L)
        (algebraMap L (w.1.adicCompletion L) (localSymbol L v x l)) =
      τ (residueEmbedding (v.adicCompletion ℚ) (w.1.adicCompletion L)
        (algebraMap L (w.1.adicCompletion L) l)) := by
  rw [algebraMap_localSymbol_apply L v w x l]
  exact normResidueSymbol_spec _ hτ _
end GroundTheory.Global.RationalSymbol
