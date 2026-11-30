-- Prove2me | Definitions.hex_a5.hex_57.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup
-- name    : GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T05:34:30.221658+00:00
-- url     : https://prove2.me/theorems/a557fae4-1b0b-4970-9518-5da186941205
-- title:
--   Formal Group
-- statement:
--   Definitions and structural lemmas for Formal Group, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_2d.hex_63.Thm_GroundTheory_LocalField_FormalGroup_existsUnique_fixedPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom


set_option autoImplicit false
namespace GroundTheory.Arith.Abelian
open PowerSeries
noncomputable section
section Poly
variable {A : Type*} [CommRing A]
def zwPoly (W : WeierstrassCurve A) (z w : A) : A :=
  z ^ 3 + W.a₁ * z * w + W.a₂ * z ^ 2 * w + W.a₃ * w ^ 2 + W.a₄ * z * w ^ 2 + W.a₆ * w ^ 3 - w
end Poly
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
def vStep (v : PowerSeries R) : PowerSeries R :=
  1 + C W.a₁ * X * v + C W.a₂ * X ^ 2 * v + C W.a₃ * X ^ 3 * v ^ 2 + C W.a₄ * X ^ 4 * v ^ 2 +
    C W.a₆ * X ^ 6 * v ^ 3
theorem vStep_sub (f g : PowerSeries R) : vStep W f - vStep W g = X * ((f - g) *
    (C W.a₁ + C W.a₂ * X + (C W.a₃ * X ^ 2 + C W.a₄ * X ^ 3) * (f + g) +
      C W.a₆ * X ^ 5 * (f ^ 2 + f * g + g ^ 2))) := by
  simp only [vStep]; ring
theorem vStep_contract (f g : PowerSeries R) (n : ℕ)
    (h : (n : ℕ∞) ≤ MvPowerSeries.order (f - g)) :
    ((n + 1 : ℕ) : ℕ∞) ≤ MvPowerSeries.order (vStep W f - vStep W g) := by
  rw [vStep_sub]
  refine le_trans ?_ MvPowerSeries.le_order_mul
  have hX : (1 : ℕ∞) ≤ MvPowerSeries.order (X : PowerSeries R) :=
    MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.2 PowerSeries.constantCoeff_X
  have h2 := le_trans h (le_trans (le_self_add) (MvPowerSeries.le_order_mul (f := f - g)
    (g := C W.a₁ + C W.a₂ * X + (C W.a₃ * X ^ 2 + C W.a₄ * X ^ 3) * (f + g) +
      C W.a₆ * X ^ 5 * (f ^ 2 + f * g + g ^ 2))))
  calc ((n + 1 : ℕ) : ℕ∞) = 1 + (n : ℕ∞) := by push_cast; ring
    _ ≤ _ := add_le_add hX h2
theorem existsUnique_vStep : ∃! v : PowerSeries R, vStep W v = v :=
  GroundTheory.LocalField.FormalGroup.existsUnique_fixedPoint (vStep W) (vStep_contract W)
def formalV : PowerSeries R := (existsUnique_vStep W).exists.choose
def formalW : PowerSeries R := X ^ 3 * formalV W
def divDiff (f : PowerSeries R) : MvPowerSeries (Fin 2) R :=
  fun d => PowerSeries.coeff (d 0 + d 1 + 1) f
section Secant
variable {A : Type*} [CommRing A] (V : WeierstrassCurve A)
def secantB (l : A) : A := 1 + V.a₂ * l + V.a₄ * l ^ 2 + V.a₆ * l ^ 3
def secantA (l n : A) : A :=
  V.a₁ * l + V.a₂ * n + V.a₃ * l ^ 2 + 2 * V.a₄ * l * n + 3 * V.a₆ * l ^ 2 * n
end Secant
def wAt {τ : Type*} (u : MvPowerSeries τ R) : MvPowerSeries τ R :=
  PowerSeries.subst u (formalW W)
def addSlope : MvPowerSeries (Fin 2) R := divDiff (formalW W)
def addIntercept : MvPowerSeries (Fin 2) R :=
  wAt W (MvPowerSeries.X 0) - addSlope W * MvPowerSeries.X 0
def thirdZ : MvPowerSeries (Fin 2) R :=
  -MvPowerSeries.X 0 - MvPowerSeries.X 1 -
    secantA (W.map MvPowerSeries.C) (addSlope W) (addIntercept W) *
      MvPowerSeries.invOfUnit (secantB (W.map MvPowerSeries.C) (addSlope W)) 1
def thirdW : MvPowerSeries (Fin 2) R := addSlope W * thirdZ W + addIntercept W
def negDen : MvPowerSeries (Fin 2) R :=
  1 - MvPowerSeries.C W.a₁ * thirdZ W - MvPowerSeries.C W.a₃ * thirdW W
def addSeries : MvPowerSeries (Fin 2) R :=
  -thirdZ W * MvPowerSeries.invOfUnit (negDen W) 1
section Map
variable {S : Type*} [CommRing S] (f : R →+* S)
end Map
section LowDegree
variable {τ : Type*}
end LowDegree
def formalG : PowerSeries R := X ^ 2 * formalV W
def gAt {τ : Type*} (u : MvPowerSeries τ R) : MvPowerSeries τ R :=
  PowerSeries.subst u (formalG W)
end
end GroundTheory.Arith.Abelian


