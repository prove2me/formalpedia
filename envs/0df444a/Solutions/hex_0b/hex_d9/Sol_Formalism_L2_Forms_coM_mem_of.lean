-- Prove2me | solution 1 for Formalism.L2.Forms.coM_mem_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T14:57:01.697712+00:00
-- url     : https://prove2.me/submissions/1c5e1da9-6c4b-4a6f-bd5d-1d96087ea3ec

import Definitions.hex_f7.hex_e4.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrRow
import Definitions.hex_11.hex_8c.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrCl
import Theorems.hex_13.hex_d7.Thm_Formalism_L2_Forms_bZg_isUnit
import Theorems.hex_44.hex_b2.Thm_Formalism_L2_Forms_atInf_inv_isUnit
import Theorems.hex_e0.hex_6e.Thm_Formalism_L2_Forms_trEv_rep
import Theorems.hex_0c.hex_bb.Thm_Formalism_L2_Forms_fnInv_fnOf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Forms
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Matrix
variable {D : D7} {u : D.what₂.Word}
variable (Tf : FormsTied D u)
  (B : D.what₂.places.Pl → (D.fm u).clsP → Matrix (Fin (D.R.N D.R.m - 1)) (Fin (D.R.N D.R.m - 1)) D.host.E)
  (hB : ∀ w c, IsUnit (B w c).det)
include hB
namespace Formalism.L2.Forms
theorem _root_.solution : ∀ w c, ∀ φ ∈ (D.fm u).Fi D.R.m,
    coMT Tf B w c (φ ((D.fm u).til c)) ∈ Formalism.MainNotions.product_first_zeroth_parts.CSpan ((D.fm u).lam D.R.m) := by
  intro w c φ hφ
  obtain ⟨Q, hQ, hE⟩ := trEv_rep Tf (B w c) (hB w c) φ hφ c
  unfold coMT
  rw [LinearMap.comp_apply, hE,
    fnInv_fnOf _ _ _ (fun τ => atInf_inv_isUnit _ (bZg_isUnit Tf (B w c) (hB w c)) τ)]
  exact hQ
end Formalism.L2.Forms
