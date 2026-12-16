-- Prove2me | solution 1 for GlobalTheory.T.exists_smoothLift_hom_affinePair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:00:21.080768+00:00
-- url     : https://prove2.me/submissions/fb38e9d1-3618-4f2b-85dc-4ca6466d41c6

import Mathlib
import Definitions.hex_e3.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothLiftHomAffinePair
import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_e6.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothLiftHomAffinePairStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_b5.hex_37.Thm_GlobalTheory_PDForm_exists_lift_pair_hom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D D' : Data) (Λ : Lift D) (Λ' : Lift D') (σ : D.R →+* D'.R) (φ : D'.X ⟶ D.X) (φ₀ : D'.X₀ ⟶ D.X₀) (hφ : φ ≫ D.s = D'.s ≫ spMap σ) (m : IsMor D.κ D.t D'.κ D'.t σ φ₀), φ₀ ≫ D.i = D'.i ≫ φ → ∀ p : Pair φ, ∃ θ : Λ.L.obj (Opposite.op p.1.2) ⟶ m.obj (Λ'.L.obj (Opposite.op p.1.1)), ∀ a, θ.φ (Λ.e (Opposite.op p.1.2) a) = Λ'.e (Opposite.op p.1.1) (_root_.GlobalTheory.CechDR.secPull D.s D'.s p a) := by
  first | exact @GlobalTheory.PDForm.exists_lift_pair_hom | exact GlobalTheory.PDForm.exists_lift_pair_hom | (intros; apply GlobalTheory.PDForm.exists_lift_pair_hom <;> assumption)
end _root_.GlobalTheory.T
