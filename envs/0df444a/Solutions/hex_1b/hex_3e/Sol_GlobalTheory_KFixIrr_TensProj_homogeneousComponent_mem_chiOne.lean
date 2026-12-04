-- Prove2me | solution 1 for GlobalTheory.KFixIrr.TensProj.homogeneousComponent_mem_chiOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:17:35.355061+00:00
-- url     : https://prove2.me/submissions/3d24696d-4646-403f-b9c9-097694519fe2

import Mathlib
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemTensSpan
import Definitions.hex_3c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorPlaceActionInjective
import Definitions.hex_d2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinFirst
import Definitions.hex_a6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterPartTensorSpan
import Theorems.hex_79.hex_d8.Thm_GlobalTheory_KFixIrr_TensProj_homogeneousComponent_fockAct1
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_19.hex_8c.Thm_GlobalTheory_KFixIrr_mem_chiOne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.KFixIrr GlobalTheory.KFixIrr.TensProj
open MvPolynomial Formalism.BasicNotions.TH
namespace GlobalTheory.KFixIrr.TensProj
theorem _root_.solution {P Q R S : ℕ} (x : ℚ) (f : Pol P Q R S) (hf : f ∈ chiOne P Q R S x) (n : ℕ) :
    homogeneousComponent n f ∈ chiOne P Q R S x := by
  rw [mem_chiOne] at hf ⊢
  intro X hX
  rw [← homogeneousComponent_fockAct1 X hX, hf X hX, map_smul]
end GlobalTheory.KFixIrr.TensProj
