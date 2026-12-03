-- Prove2me | solution 1 for Formalism.MainNotions.IntegralHeckeForms.scaleLat_inLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:23:06.955696+00:00
-- url     : https://prove2.me/submissions/d87a4e08-99af-4ddb-b0db-56e226b03ac1

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_5f.hex_d2.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCutOperator
import Definitions.hex_12.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCentralIdempotentIntegral
import Definitions.hex_c0.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWExportTransfer
import Definitions.hex_e7.hex_f3.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWLengthBaseChange
import Definitions.hex_fb.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_GaloisEquivariantKeyFunction
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Theorems.hex_87.hex_89.Thm_Formalism_MainNotions_IntegralHeckeForms_scaleLat_map
import Theorems.hex_91.hex_01.Thm_Formalism_MainNotions_IntegralHeckeForms_scaleLat_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} (Y : NExp D.R D.host D.what₂ D.LL0 N X)
open Formalism.IrreducibleCountingLemmas
variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {U : Type} [AddCommGroup U]
  [Module R U]
namespace Formalism.MainNotions.IntegralHeckeForms
theorem _root_.solution (V N' : Submodule R U) (c : R) (hN : N' ≤ V) :
    TW.scaleLat c (inLoc V N') = inLoc V (TW.scaleLat c N') := by
  unfold inLoc
  rw [scaleLat_map]
  congr 1
  apply Submodule.map_injective_of_injective V.injective_subtype
  rw [← scaleLat_map, Submodule.map_comap_subtype, Submodule.map_comap_subtype, inf_eq_right.2 hN,
    inf_eq_right.2 (scaleLat_le V N' c hN)]
end Formalism.MainNotions.IntegralHeckeForms
