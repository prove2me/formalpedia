-- Prove2me | solution 1 for GlobalTheory.T.exists_dvr_residue_lift_irreducible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:23:07.84089+00:00
-- url     : https://prove2.me/submissions/982709d3-e4a5-4487-b992-77e02bc64dce

import Mathlib
import Definitions.hex_dd.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDvrResidueLiftIrreducible
import Mathlib
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_06.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDvrResidueLiftIrreducibleStatement
import Theorems.hex_2a.hex_6a.Thm_GlobalTheory_exists_unramified_ext_residue


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.LN
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (W : Type) [CommRing W] [IsDomain W] [IsLocalRing W], CDvr W → ∀ {L : Type} [Field L] (v : ResidueField W →+* L), v.Finite → v.FormallyUnramified → ∃ (V : Type) (_ : CommRing V) (_ : IsDomain V) (_ : IsLocalRing V) (f : W →+* V) (τ : L →+* ResidueField V), CDvr V ∧ Function.Injective f ∧ IsLocalHom f ∧ (∀ ϖ : W, Irreducible ϖ → Irreducible (f ϖ)) ∧ ∀ w : W, τ (v (residue W w)) = residue V (f w) := by
  first | exact @GlobalTheory.exists_unramified_ext_residue | exact GlobalTheory.exists_unramified_ext_residue | (intros; apply GlobalTheory.exists_unramified_ext_residue <;> assumption)
end _root_.GlobalTheory.T
