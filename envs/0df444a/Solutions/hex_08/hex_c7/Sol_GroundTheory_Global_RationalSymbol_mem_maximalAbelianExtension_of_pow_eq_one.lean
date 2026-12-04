-- Prove2me | solution 1 for GroundTheory.Global.RationalSymbol.mem_maximalAbelianExtension_of_pow_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:00:15.343244+00:00
-- url     : https://prove2.me/submissions/6b637b69-1617-4030-aff1-55e99557eb7b

import Mathlib
import Definitions.hex_8e.hex_e1.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeFiniteLocalNormLeKerLocalSymbol
import Definitions.hex_8d.hex_5a.Def_GroundTheory_LocalFields_ExplicitQp
import Definitions.hex_3d.hex_07.Def_GroundTheory_LocalFields_LocalArtinTransport
import Definitions.hex_29.hex_71.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalLocal
import Theorems.hex_52.hex_b3.Thm_GroundTheory_Global_RationalSymbol_closureEquiv_algebraMap
import Theorems.hex_fb.hex_28.Thm_GroundTheory_LocalField_Padic_maximalAbelianExtension_eq_adjoin_rootsOfUnity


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
namespace GroundTheory.Global.RationalSymbol
theorem _root_.solution {y : AlgebraicClosure (v.adicCompletion ℚ)}
    {n : ℕ} (hn : 0 < n) (hy : y ^ n = 1) :
    y ∈ LocalField.maximalAbelianExtension (v.adicCompletion ℚ)
      (AlgebraicClosure (v.adicCompletion ℚ)) := by
  rw [← LocalField.mem_maximalAbelianExtension_transport_iff (padicRingEquiv v) (closureEquiv v)
    (closureEquiv_algebraMap v), LocalField.Padic.maximalAbelianExtension_eq_adjoin_rootsOfUnity]
  exact IntermediateField.subset_adjoin _ _ ⟨n, hn, by rw [← map_pow, hy, map_one]⟩
end GroundTheory.Global.RationalSymbol
