-- Prove2me | solution 1 for GlobalTheory.GLp.Model.hasLab_inhabited
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:00:50.053363+00:00
-- url     : https://prove2.me/submissions/fcbd3ec8-6d56-4a89-b245-be527550bc5f

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_a4.hex_47.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemRootsBarXSubC
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_ca.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PadicIntGLSmulMemPrincipalCongruenceFixed
import Theorems.hex_a7.hex_81.Thm_GlobalTheory_GLp_Model_hasLab_tame
import Theorems.hex_ff.hex_98.Thm_GlobalTheory_GLp_Model_isCharLab_exists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLp GlobalTheory.GLp.Model
open Polynomial GlobalTheory.GLq GlobalTheory.GLp
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.GLp.Model
theorem _root_.solution (χ : (ZMod g)ˣ →* ℂˣ) :
    ∃ f, HasLab (GLq.Model.datum g) (detRep 1 (tame χ)) f := by
  obtain ⟨c, hc⟩ := isCharLab_exists (GLq.Model.datum g) χ
  exact ⟨_, (hasLab_tame _ hc χ).2 rfl⟩
end GlobalTheory.GLp.Model
