-- Prove2me | solution 1 for Formalism.L2.Col.HXmsym_eq_JSymG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:59:40.305754+00:00
-- url     : https://prove2.me/submissions/52478f54-8a5e-4ac4-8fae-aa2f19fcc20f

import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
import Definitions.hex_59.hex_11.Def_Formalism_LocalToGlobal_Columns_TiedGlMat
import Definitions.hex_81.hex_35.Def_Formalism_LocalToGlobal_HermitianForms_DefsSym
import Definitions.hex_ab.hex_e3.Def_Formalism_LocalToGlobal_Columns_RecLevelSymF
import Theorems.hex_13.hex_c2.Thm_Formalism_L2_Col_mem_HXmsym_iff_InJSym

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
variable {κ : Type} [CommRing κ] {k' : Type} [Field k']
namespace Formalism.L2.Col
theorem _root_.solution {κ : Type} [Field κ] {n k rS t m : ℕ} (ht : 0 < t) (hn : n = k + 2 * rS + 1 + m * t + 1)
    (h : k + 2 * rS + 1 ≤ n) :
    HXmsym κ n k (k + 2 * rS + 1) t m rS h = Formalism.L2.Forms.JSymG (κ := κ) (n := n) k rS t true := by
  ext M
  have e1 := mem_HXmsym_iff_InJSym (RingEquiv.refl κ) ht hn h M
  have e2 := mem_HXmsym_iff_InJSym (RingEquiv.refl κ) ht hn h M⁻¹
  rw [show ((M : Matrix (Fin n) (Fin n) κ).map (RingEquiv.refl κ)) = M from by ext; rfl] at e1
  rw [show (((M⁻¹ : GL (Fin n) κ) : Matrix (Fin n) (Fin n) κ).map (RingEquiv.refl κ)) = ((M⁻¹ : GL (Fin n) κ) : Matrix (Fin n) (Fin n) κ) from by ext; rfl] at e2
  constructor
  · intro hM
    exact ⟨e1.mp hM, e2.mp (Subgroup.inv_mem _ hM)⟩
  · rintro ⟨h1, _⟩
    exact e1.mpr h1
end Formalism.L2.Col
