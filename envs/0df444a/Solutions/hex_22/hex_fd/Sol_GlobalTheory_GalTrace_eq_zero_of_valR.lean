-- Prove2me | solution 1 for GlobalTheory.GalTrace.eq_zero_of_valR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T04:09:30.460977+00:00
-- url     : https://prove2.me/submissions/86d08292-52e0-446e-86f0-f630f26efcc8

import Mathlib
import Definitions.hex_c1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGaloisCover
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_41.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormResFormPullFormPull
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_98.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgePullHodgeTraceHodgePull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.HodgeCoh GlobalTheory.CechDR KaehlerDifferential GlobalTheory.W1
set_option autoImplicit false
open Opposite TensorProduct Limits GlobalTheory.Points
noncomputable section
open GlobalTheory GlobalTheory.GalTrace
namespace GlobalTheory.GalTrace
theorem _root_.solution {W : Scheme.{0}} (sW : W ⟶ Sp ℂ) [LocallyOfFiniteType sW] [IsReduced W]
    {V : W.Opens} (f : Γ(W, V))
    (h : ∀ x : Sp ℂ ⟶ W, x ≫ sW = 𝟙 _ → ⊤ ≤ x ⁻¹ᵁ V → valR x V f = 0) : f = 0 := by
  rw [← basicOpen_eq_bot_iff]
  by_contra hne
  have : JacobsonSpace W := LocallyOfFiniteType.jacobsonSpace sW
  obtain ⟨c, hc, hcc⟩ := nonempty_inter_closedPoints (Z := (W.basicOpen f : Set W))
    (Set.nonempty_iff_ne_empty.2 fun e ↦ hne (SetLike.coe_injective e))
    (W.basicOpen f).isOpen.isLocallyClosed
  have h1 : ⊤ ≤ pointOfClosedPoint sW c hcc ⁻¹ᵁ W.basicOpen f :=
    (le_preimage_iff _ _).2 ((pointOfClosedPoint_apply sW c hcc _).symm ▸ hc)
  have h2 := le_preimage_mono _ (W.basicOpen_le f) h1
  have h3 := (le_preimage_basicOpen_iff _ h2 f).1 h1
  rw [h _ (pointOfClosedPoint_comp sW c hcc) h2] at h3
  exact not_isUnit_zero h3
end GlobalTheory.GalTrace
