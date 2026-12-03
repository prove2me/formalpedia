-- Prove2me | Definitions.hex_70.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsAdicCompleteIdealEps
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsAdicCompleteIdealEps
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T08:10:01.849605+00:00
-- url     : https://prove2.me/theorems/70f8d4c8-3b5b-5bff-8a6e-7d8993461b72
-- title:
--   Is Adic Complete Ideal Eps
-- statement:
--   Definitions and structural lemmas for Is Adic Complete Ideal Eps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsAdicCompleteIdealEps.lean

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c4.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IdealPart
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
namespace GlobalTheory.ConstTan
section Dual
variable {R R' : Type} [CommRing R] [CommRing R']
end Dual
abbrev idealEps : Ideal (DualNumber ℂ⟦X⟧) :=
  (Ideal.span {(PowerSeries.X : ℂ⟦X⟧)}).map (algebraMap ℂ⟦X⟧ (DualNumber ℂ⟦X⟧))
abbrev constEps : DualNumber ℂ →+* DualNumber ℂ⟦X⟧ := dualMapR (PowerSeries.C (R := ℂ))
section Jet
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
def jet (F : V → ℂ) (z : V) : DualNumber ℂ := TrivSqZeroExt.inl (F 0) + TrivSqZeroExt.inr (fderiv ℂ F 0 z)
def IsJet (x : V → ℂ⟦X⟧) (z : V) (y : DualNumber ℂ⟦X⟧) : Prop :=
  (∀ n, DifferentiableAt ℂ (fun v => PowerSeries.coeff n (x v)) 0) ∧ y.fst = x 0 ∧
    ∀ n, PowerSeries.coeff n y.snd = fderiv ℂ (fun v => PowerSeries.coeff n (x v)) 0 z
variable {z : V}
end Jet
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)]
variable {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
variable [Algebra (FractionRing ℂ) ℂ] {Y : Model Xo c β} {b : O →+* ℂ} {a : ArcIn D l β ℂ b} {χ : Sp ℂ⟦X⟧ ⟶ Y.X}
def TanRel (W : ArcWit Y a (Ideal.span {PowerSeries.X}) (PowerSeries.C (R := ℂ)) PowerSeries.X χ)
    (ν : Out.GtPt a.D₀ (epsR ℂ)) (g : Out.GtPt W.P.D.toPre (epsR ℂ⟦X⟧)) : Prop :=
  ∀ x, GenRelR (A := DualNumber ℂ⟦X⟧) W.w (g.s (W.e x)) (LB.pullGen _ _ _ (ν.s x) (spMap constEps))
def IsConstMul (W : ArcWit Y a (Ideal.span {PowerSeries.X}) (PowerSeries.C (R := ℂ)) PowerSeries.X χ) (j : ℕ)
    (x : a.D₀.X) (s₀ : a.D₀.SecB j x) (f : W.P.D.toPre.SecB j (W.e x)) (r : ℂ⟦X⟧) : Prop :=
  ∀ (Z : Type) [CommRing Z] [IsLocalRing Z] (p : Sp Z ⟶ W.P.D.toPre.P.A.left) (κ : ℂ⟦X⟧ →+* Z)
    (jf : Fin 4 → W.P.D.toPre.P.L.ι) (j₀ : Fin 4 → a.D₀.P.L.ι), p ≫ W.P.D.toPre.P.A.hom = spMap κ →
    (∀ i, ⊤ ≤ (p ≫ W.P.D.toPre.famφB (W.e x) i) ⁻¹ᵁ
      (LB.div (a.D₀.P.L.pull W.φ) W.P.D.toPre.P.L).U (fun _ => j₀ i, jf i)) →
    ∃ u : Fin 4 → Zˣ, (∀ i, (u i : Z) =
        valR (p ≫ W.P.D.toPre.famφB (W.e x) i) _ (W.w.s (fun _ => j₀ i, jf i)).val) ∧
      (∏ i, u i ^ Out.DegPre.famε j i : Zˣ) *
          valR p (LB.wchart W.P.D.toPre.P.L (W.P.D.toPre.famφB (W.e x)) jf) (f.f jf) =
        κ r * valR (p ≫ W.φ) (LB.wchart a.D₀.P.L (a.D₀.famφB x) j₀) (s₀.f j₀)
def HasConstExp (W : ArcWit Y a (Ideal.span {PowerSeries.X}) (PowerSeries.C (R := ℂ)) PowerSeries.X χ) {j : ℕ}
    (σ : Out.H0 W.P.U.LG.L j) : Prop :=
  ∃ f : ∀ y, W.P.D.toPre.SecB j y, (∀ e, W.P.U.toUnifPre.ExpandsAt e j σ f) ∧
    ∀ x : a.D₀.X, ∃ s₀ r, IsConstMul W j x s₀ (f (W.e x)) r
end GlobalTheory.ConstTan


