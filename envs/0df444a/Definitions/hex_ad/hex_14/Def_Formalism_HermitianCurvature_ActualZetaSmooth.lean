-- Prove2me | Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
-- name    : Formalism_HermitianCurvature_ActualZetaSmooth
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T04:15:58.268679+00:00
-- url     : https://prove2.me/theorems/ad1416a4-fe22-4ae2-8a93-0cfcf2a1995f
-- title:
--   Actual Zeta Smooth
-- statement:
--   Definitions and structural lemmas for Actual Zeta Smooth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/ActualZetaSmooth.lean

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ContDiff
namespace Formalism.FourierDecayAlt.NF
open Formalism.REAL Formalism.QuantumDeterminants
def IsMulZ {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp]
    [NormedAddCommGroup Wq] [NormedSpace ℂ Wq] {π : Q.Mx k r → (Wp →L[ℂ] Wp)} {π' : Q.Mx k r → (Wq →L[ℂ] Wq)}
    (W : Module.End ℂ (Q.RadSp k r z z' π π')) (f : ℂ → ℂ) : Prop :=
  ∀ Φ : Q.RadSp k r z z' π π', (W Φ : Q.Fn k r (Wq →L[ℂ] Wp)) = mulZ k r z z' f (Φ : Q.Fn k r (Wq →L[ℂ] Wp))
def MulZExists : Prop :=
  ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (z z' : Fin (2 * P.r + P.k + 1) → ℂ)
    (π : Q.Mx P.k P.r → (Wp →L[ℂ] Wp)) (π' : Q.Mx P.k P.r → (Wq →L[ℂ] Wq)),
    Q.IsPlace P z z' π π' → ∀ f : ℂ → ℂ, ContDiffOn ℝ ∞ f {ζ | P.TT < Complex.normSq ζ} →
      ∃ W : Module.End ℂ (Q.RadSp P.k P.r z z' π π'), IsMulZ W f
def ActualZetaSmooth : Prop :=
  ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (z z' : Fin (2 * P.r + P.k + 1) → ℂ)
    (π : Q.Mx P.k P.r → (Wp →L[ℂ] Wp)) (π' : Q.Mx P.k P.r → (Wq →L[ℂ] Wq)),
    Q.IsPlace P z z' π π' → ∀ (X : Q.ActualOps P.k P.r z z' π π') (f : ℂ → ℂ),
      ContDiffOn ℝ ∞ f {ζ | P.TT < Complex.normSq ζ} →
      ∀ W W₁ W₂ : Module.End ℂ (Q.RadSp P.k P.r z z' π π'), IsMulZ W f → IsMulZ W₁ (dZ f) → IsMulZ W₂ (dZb f) → ∀ Y : ℂ,
        X.t Y 1 0 * W = W * X.t Y 1 0 - W₁ * X.t Y 1 1 ∧ X.t Y 1 1 * W = W * X.t Y 1 1 ∧
        X.t Y 0 1 * W = W * X.t Y 0 1 + W₂ * X.t Y 1 1
def NFOrder0 : Prop :=
  ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (z z' : Fin (2 * P.r + P.k + 1) → ℂ)
    (π : Q.Mx P.k P.r → (Wp →L[ℂ] Wp)) (π' : Q.Mx P.k P.r → (Wq →L[ℂ] Wq)),
    Q.IsPlace P z z' π π' → ∀ (X : Q.ActualOps P.k P.r z z' π π') (d : Q.NFData P (Q.Pr (Q.RadSp P.k P.r z z' π π'))),
      Q.IsActualLevel X d.L → Fr.IsStarLevel d.L → d.Rel → (∀ Y, X.QQ Y = d.QQ Y) →
      ∀ f : ℂ → ℂ, ContDiffOn ℝ ∞ f {ζ | P.TT < Complex.normSq ζ} →
      ∀ W W₁ W₂ : Module.End ℂ (Q.RadSp P.k P.r z z' π π'), IsMulZ W f → IsMulZ W₁ (dZ f) → IsMulZ W₂ (dZb f) →
        (∀ g, Commute (d.κ g).1 W) ∧
        (∀ l ∈ Finset.Icc 1 (P.k - 1), Commute (d.SS l).1 W ∧ Commute (star (d.SS l)).1 W) ∧
        d.L.nab.1 * W = W * d.L.nab.1 + W₁ ∧ d.L.nabs.1 * W = W * d.L.nabs.1 - W₂
def NFOrder0OfParts : Prop := MulZExists → ActualZetaSmooth → NFOrder0
def RelExtra {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] (d : Q.NFData P A) : Prop :=
  d.L.nabs * d.L.nab - d.L.nab * d.L.nabs = (d.κ fun ρ => ((2 * M.aC P ρ * P.TT : ℝ) : ℂ)) * d.L.GGi * d.L.GGi ∧
  ∀ l ∈ Finset.Icc 1 (P.k - 1), (d.SS l * star (d.SS l) = d.κ fun ρ => ((M.NrmDown P l ρ : ℝ) : ℂ)) ∧
    ∀ j ∈ Finset.Icc 1 (P.k - 1), j ≠ l →
      d.SS j * d.SS l * (d.κ fun ρ => ((M.rho P ρ j - M.rho P ρ l - 1 : ℝ) : ℂ)) =
        d.SS l * d.SS j * (d.κ fun ρ => ((M.rho P ρ j - M.rho P ρ l + 1 : ℝ) : ℂ)) ∧
      star (d.SS l) * d.SS j = d.SS j * star (d.SS l)
def SExtra : Prop :=
  ∀ (P : M.Par) (A : Type) [Ring A] [StarRing A] [Algebra ℂ A] (d : Q.NFData P A), P.OK → Fr.IsStarLevel d.L → d.Rel →
    Wd.IsStart d.QQ (M.qC P) → RelExtra d
end Formalism.FourierDecayAlt.NF


