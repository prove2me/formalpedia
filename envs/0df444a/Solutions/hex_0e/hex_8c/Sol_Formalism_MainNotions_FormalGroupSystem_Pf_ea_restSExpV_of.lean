-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.ea_restSExpV_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:17:35.724559+00:00
-- url     : https://prove2.me/submissions/aa90743f-d20a-406e-860a-56e1957811d3

import Definitions.hex_38.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaRestSExpV
import Definitions.hex_98.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_DworkExponentialRestrictions
import Definitions.hex_16.hex_4e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaRestSExpVOf
import Theorems.hex_db.hex_22.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_reduce
import Theorems.hex_8e.hex_87.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_Simeq_refl
import Theorems.hex_60.hex_69.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_IntR_mul
import Theorems.hex_3a.hex_e1.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_atPi_map_ThZA
import Theorems.hex_a2.hex_93.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_coordZA_const
import Theorems.hex_03.hex_e3.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_exists_mu
import Theorems.hex_38.hex_10.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_map_map_tower
import Theorems.hex_b3.hex_2c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_Gser_const
import Theorems.hex_f2.hex_15.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_be_const
import Theorems.hex_a6.hex_88.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_coordZA_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.InvariantFactorPaths.G7 (lgF lamF Gser Aser Aser')
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (X : Sys p) (hB : RestBeta p) (hG : ea_RestGcV X) : ea_RestSExpV X := by
  intro hD be hbe j v K1 _ _ K' _ _ _ _ vp hvp
  obtain ⟨c, hc, hβ⟩ := hB (X.std v).five_le hD be hbe
  obtain ⟨μ, h0, hμ, h1⟩ := exists_mu p K' vp hvp
  obtain ⟨u, hu, V, hV, hEq⟩ := hG c hc j v K' vp hvp μ h0 h1
  obtain ⟨V', hV', hR⟩ := ea_reduce p
    (fun e : Eidx (X.G.P.n' v) (NN X.G.P.m X.t j) (NN X.G.P.m X.t (j + 1)) => (Sum.inl ⟨v, e⟩ : X.EA j ⊕ X.EA j))
    (fun e => Sum.inr ⟨v, e⟩) be (th_be_const hbe) _ _ (th_Gser_const _ _) (fun _ => hβ) _ (ea_Simeq_refl p _)
    K' vp μ h0 hμ h1 (X.coordZA K' j) (coordZA_const X K' j) (th_coordZA_int X K' vp j)
  refine ⟨u, hu, V * V', IntR_mul hV hV', ?_⟩
  rw [atPi_map_ThZA, map_map_tower, hR]
  unfold ea_GtV at hEq
  rw [hEq, mul_assoc]
end Formalism.MainNotions.FormalGroupSystem.Pf
