-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCSchur.Aop_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:02:44.286047+00:00
-- url     : https://prove2.me/submissions/56a02b16-02ad-4662-9ee0-7fe3336d159a

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Theorems.hex_99.hex_de.Thm_Formalism_MainNotions_BridgeCSchur_SqRep_inv_apply
import Theorems.hex_12.hex_91.Thm_Formalism_MainNotions_BridgeCSchur_SqRep_inner_left
import Theorems.hex_ff.hex_2d.Thm_Formalism_MainNotions_BridgeCSchur_Iint_left
import Theorems.hex_73.hex_6e.Thm_Formalism_MainNotions_BridgeCSchur_Aop_inner

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSchur
open Formalism.MainNotions.S
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul G] [MeasurableInv G]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {μ : Measure G} {ρ : G → (H →L[ℂ] H)}
variable [CompleteSpace H]
namespace Formalism.MainNotions.BridgeCSchur
theorem _root_.solution [μ.IsMulLeftInvariant] (h : SqRep μ ρ) (v v' : H) (a : G) : Commute (Aop h v v') (ρ a) := by
  have key : ∀ w w' : H, ⟪w, Aop h v v' (ρ a w')⟫_ℂ = ⟪w, ρ a (Aop h v v' w')⟫_ℂ := by
    intro w w'
    have e1 : ⟪w, ρ a (Aop h v v' w')⟫_ℂ = ⟪ρ a⁻¹ w, Aop h v v' w'⟫_ℂ := by
      rw [h.inner_left a⁻¹ w, inv_inv]
    rw [e1, Aop_inner h v v' w (ρ a w'), Aop_inner h v v' (ρ a⁻¹ w) w',
      ← Iint_left h a v (ρ a⁻¹ w) v' w', h.inv_apply]
  show Aop h v v' * ρ a = ρ a * Aop h v v'
  ext w'
  apply ext_inner_left ℂ
  intro w
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
  exact key w w'
end Formalism.MainNotions.BridgeCSchur
