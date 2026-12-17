-- Prove2me | solution 1 for GlobalTheory.T.mongeAmpereIntegral_invariant_homeomorph_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:37:11.355864+00:00
-- url     : https://prove2.me/submissions/694eeef3-f979-4c50-b009-57e9dfe14b38

import Mathlib
import Definitions.hex_52.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MongeAmpereIntegralInvariantHomeomorphTransport
import Definitions.hex_4f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PnPosOfGeneratesAt
import Definitions.hex_07.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MongeAmpereIntegralInvariantHomeomorphTransportStatement
import Theorems.hex_8f.hex_8e.Thm_GlobalTheory_Adopt_mongeAmpereIntegral_invariant_homeomorph_transport
import Theorems.hex_f4.hex_cf.Thm_GlobalTheory_IsPolynomialFunction_continuous
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_de.hex_69.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_SmoothFn_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ArInt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CxPts GlobalTheory.Mean4O.CombForm
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (e : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] [CompactSpace X] [T2Space X] [CompactSpace X'] [T2Space X'] (A : FinHolAtlas e X) (h : X ≃ₜ X') (Φ : Fin e → LocPot X') (g : X' → ℝ), (∀ i, IsPotential (tAtlas A h) (Φ i)) → Continuous g → mInt (tAtlas A h) Φ g = mInt A (fun i => (Φ i).pullback h h.continuous) (g ∘ h) := by
  first | exact @GlobalTheory.Adopt.mongeAmpereIntegral_invariant_homeomorph_transport | exact GlobalTheory.Adopt.mongeAmpereIntegral_invariant_homeomorph_transport | (intros; apply GlobalTheory.Adopt.mongeAmpereIntegral_invariant_homeomorph_transport <;> assumption)
end _root_.GlobalTheory.T
