-- Prove2me | solution 1 for GlobalTheory.ArcPts.FPts.lev_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:33:49.749912+00:00
-- url     : https://prove2.me/submissions/eb0bd580-346a-4668-9a2d-cc83cc412f45

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_7c.hex_17.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_DegeneratingToriPeriodMapEqBaseOfYEqZero
import Definitions.hex_ca.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfForallExistsLsumETwoPi
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcPts
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)]
variable {S : Scheme.{0}}
variable {A : AnArc (𝓞 E)} {t : SAB H S} {y : Sp ℂ⸨X⸩ ⟶ S}
omit [StarRing (𝓞 E)]
namespace GlobalTheory.ArcPts
namespace FPts
theorem _root_.solution {V : Type} [AddCommGroup V] {act : 𝓞 E → V → V} {I : ℕ → Type} {F : Type} [Field F]
    {y₁ : Sp F ⟶ S} {φ : ∀ j, I j → V → F} (Θ : FPts act t y₁ φ) (k : ℕ) (hk : 1 ≤ k) (i₀ : I k) (z₀ : V)
    (h : φ k i₀ z₀ ≠ 0) : Θ.Lev k 1 (φ k) := by
  refine ⟨one_pow _, ⟨by omega, i₀, i₀, fun _ hz => hz, z₀, h⟩, fun i i' z j hj => ?_⟩
  rw [_root_.mul_one] at hj ⊢
  have hj' : ⊤ ≤ (fib (Θ.x z) ≫ pullback.fst t.G.hom y₁) ⁻¹ᵁ t.PP.L.U j := by
    rw [fib, pullback.lift_fst]; exact hj
  rw [Θ.val k hk i z j hj', Θ.val k hk i' z j hj']
  ring
end FPts
end GlobalTheory.ArcPts
