-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.etale_tate_twist_sections_flat_of_quotient_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:05:14.254361+00:00
-- url     : https://prove2.me/submissions/14e6aeea-cdf1-4f1e-aac2-eadd12485043

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_51.hex_fb.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistSheafFlat
import Definitions.hex_cc.hex_ff.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistSectionsFlatOfQuotientIso
import Theorems.hex_89.hex_e0.Thm_LateralTheory_EtaleFoundations_TwFlat_flat_of_nontrivial
import Theorems.hex_9e.hex_73.Thm_LateralTheory_EtaleFoundations_TwFlat_shf_loc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
noncomputable section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
namespace LateralTheory.EtaleFoundations
theorem _root_.solution : LateralTheory.EtaleFoundations.EtaleTateTwistSheafFlat := by
  intro q _ i
  obtain ⟨h1, h2⟩ := LateralTheory.EtaleFoundations.TwFlat.shf_loc (ZMod q) (Scheme.Γ ⋙ twF q i)
  refine ⟨Scheme.Γ ⋙ twF q i, toSheafify Scheme.etaleTopology _, h1, h2, fun U hU => ?_⟩
  have : Nonempty (⊤ : U.Opens) := ⟨⟨hU.some, trivial⟩⟩
  exact LateralTheory.EtaleFoundations.TwFlat.flat_of_nontrivial (A := Γ(U, ⊤)) i
end LateralTheory.EtaleFoundations
