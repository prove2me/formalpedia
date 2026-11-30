-- Prove2me | Definitions.hex_34.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsDivPushSheetSum
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsDivPushSheetSum
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T10:09:35.691166+00:00
-- url     : https://prove2.me/theorems/34b4a772-f6ec-4cf0-ba36-0362c47f90e5
-- title:
--   Statements Div Push Sheet Sum
-- statement:
--   Definitions and structural lemmas for Statements Div Push Sheet Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/StatementsDivPushSheetSum.lean

import Mathlib
import Definitions.hex_c7.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivPushA
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_93.hex_ab.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_KerEqBotOfCoord
import Definitions.hex_a2.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedC
import Definitions.hex_45.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivPushC
import Definitions.hex_c1.hex_8d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_SNCAtlas
import Definitions.hex_f4.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsArith
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.Targets
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M
section DivPt
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P J : Ideal (MRing ι)} {e n : ℕ}
def divPt (R : AnLogRes P J e) (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)) (x : R.X) :
    ((k : K) → ι k) → ℂ :=
  (Ψ (segre (R.lift x x)) 0)⁻¹ • segre (R.lift x x)
end DivPt
def DivPushSheetSum.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P J : Ideal (MRing ι)) (n : ℕ)
    (R : AnLogRes P J (n + 1)) (L : Fin n → HermLine ι) (A B : HermLine ι) (s : MRing ι)
    (r : ℕ) (m : Fin r → ℕ) (W : Fin r → Set R.X) (BW : ∀ k, FinHolAtlas n (W k))
    (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)),
    IsArithVar P (n + 2) → (∀ j, IsSmoothHerm (L j)) → IsSmoothHerm A → IsSmoothHerm B →
    B.a = 0 → IsSectionOn P A s →
    IsSNC R.A (potOf R A) (fun x y => eval (R.lift x y) (map (Int.castRingHom ℂ) s)) m W →
    (∀ k, HoloMap (BW k) R.A Subtype.val) →
    (∀ W' ∈ divSupp P s, IsHorizontal W' → IsGoodProj W' Ψ) →
    ∀ᵐ y, ∀ W' ∈ divSupp P s, IsHorizontal W' → ∀ w ∈ fibre W' Ψ y,
      ∑ k, (m k : ℝ) * ∑ᶠ x ∈ {x : W k | projCoord R Ψ (x : R.X) = y ∧ divPt R Ψ (x : R.X) = w},
          Real.log (B.h (R.lift x x)) *
            pushDens (BW k) (fun i => (potOf R (L i)).pullback Subtype.val continuous_subtype_val)
              (projCoord R Ψ ∘ Subtype.val) x =
        (multAt (P ⊔ Ideal.span {s}) W' : ℝ) *
          sheetDensity W' Ψ (pot L) (fun z => Real.log (B.h z)) y w
section Inhabitants
open GroundTheory.Heights₂.Heights.Inter
def trivLine : HermLine (PBlk 2) :=
  HermLine.ofWeight (fun _ => 0) (fun _ _ _ => rfl)
end Inhabitants
end GroundTheory.Heights₂.Heights.Targets


