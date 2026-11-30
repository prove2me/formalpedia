-- Prove2me | solution 1 for GlobalTheory.inZh_iff_kills_adapted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:21:32.469503+00:00
-- url     : https://prove2.me/submissions/2581138c-f5fc-4d08-a985-18f0fc60ca95

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_13.hex_08.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InZhGeoInjStable
import Definitions.hex_8c.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_InZhIffKillsAdapted
import Theorems.hex_16.hex_8a.Thm_GlobalTheory_ZPart_inZh_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
set_option autoImplicit false
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (n : ℕ) (Λ : GenLat E n) (N ℓ : ℕ), ℓ.Prime → 0 < N → ∀ (A : Adapt Λ N ℓ) (T : Over Xo.X) (u : Fin n → (T ⟶ Xo.univ.t.G)), (∀ b, (∃ j : ℕ, u b ^ (ℓ ^ j) = 1)) → (InZh Xo Λ N u ↔ Kills Xo (A.p * A.q) u) ∧ (InZh Xo Λ (A.k * N) u ↔ Kills Xo (A.p * A.q) u) := by
  intro E _ _ _ H Dw l Xo n Λ N ℓ _ _ A T u hu
  refine ⟨?_, ZPart.inZh_iff Xo A u hu A.k A.cop⟩
  have h1 := ZPart.inZh_iff Xo A u hu 1 (Nat.coprime_one_left ℓ)
  rwa [Nat.one_mul] at h1
end GlobalTheory
