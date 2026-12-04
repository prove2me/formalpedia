-- Prove2me | solution 1 for Formalism.L2.Col.isInertNbr_par
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:46:50.562716+00:00
-- url     : https://prove2.me/submissions/18e1ff58-2541-46b2-afb9-473eca41af5d

import Definitions.hex_63.hex_18.Def_Formalism_LocalToGlobal_Columns_HeckeInertSq
import Definitions.hex_98.hex_f3.Def_Formalism_LocalToGlobal_Columns_PathCountSymmetricHolds
import Definitions.hex_95.hex_1c.Def_Formalism_LocalToGlobal_Columns_HeckeInertComm
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_55.hex_b4.Thm_Formalism_L2_Col_hi_quot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module Pointwise
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {γ δ : 𝓞 E} (hgd : γ + δ = 1) {X X' Y Y' : Submodule (𝓞 E) (Sp E n)}
    (hXX' : HiRel γ X X') (hYY' : HiRel γ Y Y') (hXY : HiRel δ X Y) (hX'Y' : HiRel δ X' Y')
    {P : Ideal (𝓞 E)} {s : List ℕ} (h : IsInertNbr P s X Y) : IsInertNbr P s X' Y' := by
  obtain ⟨⟨e1⟩, ⟨e2⟩⟩ := h
  obtain ⟨q1⟩ := hi_quot hgd hXX' hYY' hXY hX'Y'
  obtain ⟨q2⟩ := hi_quot hgd hYY' hXX' hXY.symm hX'Y'.symm
  exact ⟨⟨q1.symm.trans e1⟩, ⟨q2.symm.trans e2⟩⟩
end Formalism.L2.Col
