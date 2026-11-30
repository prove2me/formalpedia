-- Prove2me | solution 1 for Formalism.MainNotions.IntegralHeckeForms.isLatIn_of_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T17:14:17.242723+00:00
-- url     : https://prove2.me/submissions/05be08be-8c77-4031-818c-5e9ae2e1ed7e

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_5f.hex_d2.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCutOperator
import Definitions.hex_12.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCentralIdempotentIntegral
import Definitions.hex_c0.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWExportTransfer
import Definitions.hex_e7.hex_f3.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWLengthBaseChange
import Definitions.hex_fb.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_GaloisEquivariantKeyFunction
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Theorems.hex_65.hex_a3.Thm_Formalism_MainNotions_IntegralHeckeForms_scaleLat_le_self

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
namespace Formalism.MainNotions.IntegralHeckeForms
theorem _root_.solution {R U : Type} [CommRing R] [AddCommGroup U] [Module R U]
    (hU : ∀ (r : R) (x : U), r ≠ 0 → r • x = 0 → x = 0) (c : R) (hc : c ≠ 0) (P V : Submodule R U)
    (hP : P ≤ V) (h : IsLatIn (TW.scaleLat c P) V) : IsLatIn P V := by
  refine ⟨Submodule.fg_of_fg_map_injective (LinearMap.lsmul R U c) ?_ h.1, hP, fun x hx => ?_⟩
  · rw [injective_iff_map_eq_zero]
    exact fun x hx => hU c x hc hx
  · obtain ⟨d, hd, hdx⟩ := h.2.2 x hx
    exact ⟨d, hd, scaleLat_le_self c P hdx⟩
end Formalism.MainNotions.IntegralHeckeForms
