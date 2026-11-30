-- Prove2me | solution 1 for GlobalTheory.HeckeFrCompare.hkPt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:12:19.375534+00:00
-- url     : https://prove2.me/submissions/87a76a2c-a6a9-4e27-a15a-ba80dde07e62

import Mathlib
import Definitions.hex_0e.hex_65.Def_Formalism_LocalToGlobal_ProjectiveLattices_HeckeFr
import Definitions.hex_e5.hex_99.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_FibrePushforward
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_11.hex_03.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HkRelFrOfTransportIff
import Theorems.hex_30.hex_ae.Thm_GlobalTheory_HeckeFrCompare_isog_iff
import Theorems.hex_1b.hex_cf.Thm_GlobalTheory_HeckeFrCompare_lie_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeckeFrCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l}
variable {c : Coeff l} {𝔓 : Ideal (𝓞 E)} {p : ℕ}
namespace GlobalTheory.HeckeFrCompare
theorem _root_.solution (h : IsSplitOff l 𝔓 p) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra c.F Ω]
    (sTr : ∀ (y z : FrPt Xo c Ω), (pullback Xo.univ.t.G.hom y.x ⟶ pullback Xo.univ.t.G.hom z.x) → Prop)
    (y : FrPt Xo c Ω) (C : Subgroup (Over.mk y.x ⟶ Xo.univ.t.G)) (z : FrPt Xo c Ω) :
    HkPt p sTr y C z ↔ ∃ ψ : Gx y.x ⟶ Gx z.x, IsHeckeIsog p C ψ ∧ (∀ τ j, IsLieImg p ψ (y.u τ j) (z.u τ j)) ∧
      sTr y z ((conj y.x z.x).symm ψ) := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap c.F Ω).injective
  have hp : (p : Ω) ≠ 0 := Nat.cast_ne_zero.2 h.2.2.1.ne_zero
  have hc : p.Coprime l.M' := (Nat.Prime.coprime_iff_not_dvd h.2.2.1).2 h.2.2.2.2
  rw [← (conj y.x z.x).exists_congr_right]
  refine exists_congr fun ψ => ?_
  rw [← isog_iff hc, Equiv.symm_apply_apply, exists_and_right]
  refine and_congr_right fun _ => and_congr_left fun _ => forall₂_congr fun τ j => ?_
  rw [← lie_iff hp]
  exact ⟨fun h => ⟨y.tan τ j, z.tan τ j, h⟩, fun h => h.2.2⟩
end GlobalTheory.HeckeFrCompare
