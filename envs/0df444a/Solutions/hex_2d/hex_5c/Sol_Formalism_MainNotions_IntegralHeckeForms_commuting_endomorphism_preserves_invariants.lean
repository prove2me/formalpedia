-- Prove2me | solution 1 for Formalism.MainNotions.IntegralHeckeForms.commuting_endomorphism_preserves_invariants
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:41:54.207711+00:00
-- url     : https://prove2.me/submissions/cfb4c30c-44eb-4492-a8de-162b9a6a92af

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_5f.hex_d2.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCutOperator
import Definitions.hex_12.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCentralIdempotentIntegral
import Definitions.hex_c0.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWExportTransfer
import Definitions.hex_e7.hex_f3.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWLengthBaseChange
import Definitions.hex_fb.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_GaloisEquivariantKeyFunction
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Theorems.hex_02.hex_fa.Thm_Formalism_MainNotions_IntegralHeckeForms_mem_invariant_forms
import Theorems.hex_ea.hex_de.Thm_Formalism_MainNotions_IntegralHeckeForms_eG_commT
import Theorems.hex_c8.hex_e1.Thm_Formalism_MainNotions_IntegralHeckeForms_commuting_endomorphism_preserves_forms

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
namespace Formalism.MainNotions.IntegralHeckeForms
theorem _root_.solution (i : X.Tw) (j : ℕ) (b : Bool) (T : Module.End (FractionRing (X.O i)) (Y.Fm i j b))
    (hT : ∀ g, (Y.actG i j b g).toLinearMap ∘ₗ T = T ∘ₗ (Y.actG i j b g).toLinearMap) {x : Y.Fm i j b}
    (hx : x ∈ V0 Y i j b) : T x ∈ V0 Y i j b := by
  rw [mem_invariant_forms] at hx ⊢
  exact ⟨commuting_endomorphism_preserves_forms Y i j b T hT hx.1, by rw [eG_commT Y i j b T hT, hx.2]⟩
end Formalism.MainNotions.IntegralHeckeForms
