-- Prove2me | Definitions.hex_95.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsNumberFieldDefiningCmCurveHoms
-- name    : Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsNumberFieldDefiningCmCurveHoms
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T10:23:54.976357+00:00
-- url     : https://prove2.me/theorems/950aacfa-f4ea-4d7a-91b0-e8d2f042dea0
-- title:
--   Exists Number Field Defining Cm Curve Homs
-- statement:
--   Definitions and structural lemmas for Exists Number Field Defining Cm Curve Homs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsNumberFieldDefiningCmCurveHoms.lean

import Mathlib
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_8a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolFibreIdCompCancel
import Definitions.hex_0e.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HomDerivativeClosure
import Definitions.hex_b8.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HomDerivBaseChange
import Definitions.hex_81.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EllipticCurveLatticeBaseChangeStable
import Definitions.hex_2e.hex_43.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MultiplierIffExistsHom
import Definitions.hex_ad.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HomDerivDescendsToNumberField
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
open scoped CategoryTheory.Obj UpperHalfPlane
namespace GlobalTheory.CommonField
def Curve {R : Type} [CommRing R] (P : Out.PolAV (Sp R)) (v : epsR R ⟶ P.A) (Lf : (R →+* ℂ) → PeriodPair) : Prop :=
  P.g = 1 ∧ IsLieBasis ![v] ∧ (∀ (R' : Type) [CommRing R'] (f' : R →+* R') (P' : Out.PolAV (Sp R')) (φ' : P'.A.left ⟶ P.A.left) (v' : epsR R' ⟶ P'.A), IsPolFibre f' P P' φ' → IsVecOver f' φ' v v' → IsLieBasis ![v']) ∧ ∀ s' : R →+* ℂ, (∀ (P' : Out.PolAV (Sp ℂ)) (φ' : P'.A.left ⟶ P.A.left) (v' : epsR ℂ ⟶ P'.A) (u' : HolUnif P'.A P'.L P'.g) (w' : Fin P'.g → ℂ), IsPolFibre s' P P' φ' → IsVecOver s' φ' v v' → u'.IsDiff w' v' → w' ≠ 0 ∧ ∀ z : ℂ, z ∈ (Lf s').lattice ↔ z • w' ∈ u'.Λ)
def HomOf {R R₁ : Type} [CommRing R] [CommRing R₁] (ρ : R →+* R₁) (P : Out.PolAV (Sp R)) (v : epsR R ⟶ P.A)
    (Q : Out.PolAV (Sp R)) (t : epsR R ⟶ Q.A) (a : R₁) : Prop :=
  ∀ (P₁ Q₁ : Out.PolAV (Sp R₁)) (φ₁ : P₁.A.left ⟶ P.A.left) (ψ₁ : Q₁.A.left ⟶ Q.A.left) (v₁ : epsR R₁ ⟶ P₁.A) (t₁ : epsR R₁ ⟶ Q₁.A), IsPolFibre ρ P P₁ φ₁ → IsPolFibre ρ Q Q₁ ψ₁ → IsVecOver ρ φ₁ v v₁ → IsVecOver ρ ψ₁ t t₁ → ∃ f₁ : P₁.A ⟶ Q₁.A, IsMonHom f₁ ∧ IsLieComb ![a] ![t₁] (v₁ ≫ f₁)
def multipliers (L L' : PeriodPair) : Submodule ℤ ℂ where
  carrier := {α | ∀ z ∈ L.lattice, α * z ∈ L'.lattice}
  add_mem' ha hb z hz := by rw [add_mul]; exact add_mem (ha z hz) (hb z hz)
  zero_mem' z _ := by rw [zero_mul]; exact zero_mem _
  smul_mem' n a ha z hz := by rw [smul_mul_assoc]; exact Submodule.smul_mem _ n (ha z hz)
def DefinedOver {R : Type} [CommRing R] {k : IntermediateField ℚ ℂ} (ρ : R →+* k) (P : Out.PolAV (Sp R))
    (v : epsR R ⟶ P.A) (Q : Out.PolAV (Sp R)) (t : epsR R ⟶ Q.A) (N : IntermediateField ℚ ℂ) (α : ℂ) : Prop :=
  ∃ (hk : k ≤ N) (a : N), (a : ℂ) = α ∧ HomOf ((IntermediateField.inclusion hk).toRingHom.comp ρ) P v Q t a
end GlobalTheory.CommonField


