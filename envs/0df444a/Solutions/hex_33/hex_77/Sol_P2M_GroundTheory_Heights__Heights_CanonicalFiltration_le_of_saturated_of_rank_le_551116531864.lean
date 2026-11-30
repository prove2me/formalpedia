-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_CanonicalFiltration_le_of_saturated_of_rank_le_551116531864
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:08:27.804161+00:00
-- url     : https://prove2.me/submissions/a057bdbf-816c-41b0-8811-a5c2718ef0f9

import Mathlib
import Definitions.hex_15.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_Slopes
import Definitions.hex_f0.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_StatementsSupInf
import Definitions.hex_fd.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_PCanonicalFiltration
import Theorems.hex_8e.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_HermitianExtension_finrank_eq_7a942c89c61a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.CanonicalFiltration
variable {K : Type} [Field K] [NumberField K] (E : HermitianBundle.{0} K)
namespace GroundTheory.Heights₂.Heights.CanonicalFiltration
theorem _root_.solution {F H : Submodule (𝓞 K) E.carrier} (hF : E.Saturated F)
    (hFH : F ≤ H) (hr : E.rank H ≤ E.rank F) : H ≤ F := by
  intro x hx
  set N : Submodule (𝓞 K) H := F.comap H.subtype
  have hN : Module.finrank (𝓞 K) N = E.rank F := (Submodule.comapSubtypeEquivOfLe hFH).finrank_eq
  have hq := Submodule.finrank_quotient_add_finrank N
  have hH : Module.finrank (𝓞 K) H = E.rank H := rfl
  have h0 : Module.finrank (𝓞 K) (H ⧸ N) = 0 := by omega
  have htor := Module.finrank_eq_zero_iff_isTorsion.mp h0
  obtain ⟨⟨a, ha⟩, hax⟩ := @htor (Submodule.Quotient.mk (⟨x, hx⟩ : H))
  have hmk : Submodule.Quotient.mk (p := N) (a • (⟨x, hx⟩ : H)) = 0 := by
    rw [Submodule.Quotient.mk_smul]
    exact hax
  have hmem := (Submodule.Quotient.mk_eq_zero N).mp hmk
  exact hF a x (nonZeroDivisors.ne_zero ha) hmem
end GroundTheory.Heights₂.Heights.CanonicalFiltration
