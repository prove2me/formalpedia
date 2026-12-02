-- Prove2me | solution 1 for Formalism.L2.Fam.DivCQ.QpOf_muAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:14:21.704743+00:00
-- url     : https://prove2.me/submissions/fe379667-d356-42be-ad88-b9d240ac80ce

import Definitions.hex_6b.hex_1b.Def_Formalism_LocalToGlobal_UnitaryNorms_CharDiv
import Definitions.hex_70.hex_16.Def_Formalism_LocalToGlobal_UnitaryNorms_UnrAEPf
import Definitions.hex_29.hex_8e.Def_Formalism_LocalToGlobal_NumberFieldFamilies_RamifiedPrimesTrivialTuple
import Theorems.hex_51.hex_28.Thm_Formalism_L2_Fam_DivCQ_mem_QpOf
import Theorems.hex_b9.hex_2b.Thm_Formalism_L2_Fam_DivCQ_unrAt_one
import Theorems.hex_16.hex_49.Thm_Formalism_L2_Fam_DivCQ_unrAt_mul
import Theorems.hex_90.hex_1e.Thm_Formalism_L2_Fam_DivCQ_delAt_unr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.DivCQ
open Formalism.BasicNotions Formalism.L2.Host
variable {D : D7} {C : CharFrame D} {nch : NChoice D}
namespace Formalism.L2.Fam.DivCQ
theorem _root_.solution (Tp : TupTied D C nch) (hf : XiRamFin Tp) (w : D.what₂.places.Pl) :
    D.what₂.places.resChar w ∉ QpOf Tp hf (D.what₂.muAt w) := by
  intro hm
  obtain ⟨-, v, hv, hnu⟩ := (mem_QpOf Tp hf _ _).1 hm
  by_cases h0 : D.what₂.muAt w = D.what₂.mu0
  · rw [h0, Tp.trueColumnChoices_heckeChar_reference_eq_one] at hnu
    exact hnu (unrAt_one v)
  · have ht : D.what₂.muAt w = D.what₂.muTw w := (D.what₂.muAt_or w).resolve_left h0
    rw [ht, Tp.xi_tw] at hnu
    exact hnu (unrAt_mul (delAt_unr _ (D.what₂.places.resChar_prime w) v hv)
      (fun x _ => (Tp.psi_is w h0).atl v hv x))
end Formalism.L2.Fam.DivCQ
