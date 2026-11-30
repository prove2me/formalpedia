-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCSchur.Iint_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T09:09:12.97197+00:00
-- url     : https://prove2.me/submissions/38e325e9-639b-45ba-b0aa-7e8dbfad0807

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Theorems.hex_12.hex_91.Thm_Formalism_MainNotions_BridgeCSchur_SqRep_inner_left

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
namespace Formalism.MainNotions.BridgeCSchur
theorem _root_.solution [μ.IsInvInvariant] (h : SqRep μ ρ) (v w v' w' : H) : Iint μ ρ v w v' w' = Iint μ ρ w' v' w v := by
  unfold Iint
  have e : ∀ g, ⟪w, ρ g v⟫_ℂ * star ⟪w', ρ g v'⟫_ℂ
      = ⟪v', ρ g⁻¹ w'⟫_ℂ * star ⟪v, ρ g⁻¹ w⟫_ℂ := by
    intro g
    rw [← h.inner_left g v' w', ← h.inner_left g v w, star_inner_lemma_2 w' (ρ g v'),
      star_inner_lemma_2 (ρ g v) w]
    exact mul_comm _ _
  simp_rw [e]
  first
  | exact integral_inv_eq_self (fun g => ⟪v', ρ g w'⟫_ℂ * star ⟪v, ρ g w⟫_ℂ) μ
  | exact integral_inv_eq_self (fun g => ⟪v', ρ g w'⟫_ℂ * star ⟪v, ρ g w⟫_ℂ)
end Formalism.MainNotions.BridgeCSchur
