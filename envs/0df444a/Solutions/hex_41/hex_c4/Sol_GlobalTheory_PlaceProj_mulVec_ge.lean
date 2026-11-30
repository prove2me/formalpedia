-- Prove2me | solution 1 for GlobalTheory.PlaceProj.mulVec_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:05:38.059256+00:00
-- url     : https://prove2.me/submissions/5e5d71f6-dc29-4e5b-81c3-4b4bb310e075

import Mathlib
import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_5d.hex_a6.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_LinEig
import Definitions.hex_6e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsNotMemForallMem
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_fc.hex_59.Thm_Formalism_BaseCaseIdentities_OrdGE_sum
import Theorems.hex_a3.hex_ad.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul_int
import Theorems.hex_2c.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism.L2.FormalSeriesBounds Matrix
open GlobalTheory GlobalTheory.PlaceProj
variable {C : Type} [Field C] {V : VF C}
namespace GlobalTheory.PlaceProj
theorem _root_.solution {n : Type} [Fintype n] {X : Matrix n n C} (hX : ∀ i j, V.Ge 0 (X i j)) {w : ℝ} {v : n → C}
    (hv : ∀ i, V.Ge w (v i)) (i : n) : V.Ge w ((X *ᵥ v) i) :=
  VF.Ge.sum fun j _ => (hX i j).mul_int (hv j)
end GlobalTheory.PlaceProj
