-- Prove2me | solution 1 for Formalism.L2.Col.lamGen_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:49:46.557155+00:00
-- url     : https://prove2.me/submissions/40737a05-d171-4e5e-b98d-8ab38909ce5b

import Mathlib
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Theorems.hex_7b.hex_1c.Thm_Formalism_L2_Col_supChar_inv
import Theorems.hex_c3.hex_16.Thm_Formalism_L2_Col_detChar_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {κ K : Type} [CommRing κ] [Field K] {n r : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (ψ : AddChar κ K) (χ : ℕ → κˣ →* Kˣ) (a : ℕ) (bl : List ℕ) (S : Finset ℕ) :
    lamGen ψ⁻¹ (fun s => (χ s)⁻¹) n a bl S = (lamGen ψ χ n a bl S)⁻¹ := by
  unfold lamGen
  rw [supChar_inv, detChar_inv, mul_inv]
  rfl
end Formalism.L2.Col
