-- Prove2me | Definitions.hex_43.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeightWhittakerTransformIdentity
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeightWhittakerTransformIdentity
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:55.372957+00:00
-- url     : https://prove2.me/theorems/437e7dd4-f1cd-5cec-a1bf-fb5ba3d2c882
-- title:
--   Real Weight Whittaker Transform Identity
-- statement:
--   Definitions and structural lemmas for Real Weight Whittaker Transform Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeightWhittakerTransformIdentity.lean

import Definitions.hex_33.hex_f6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerRealPlaces_RealZetaIntegralGL2
import Definitions.hex_cd.hex_6f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealSharpBounds_Bounds
import Definitions.hex_d8.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValMeasurableEmbedding
import Theorems.hex_20.hex_87.Thm_GroundTheory_Automorphic_Spherical_DomLE_refl
import Theorems.hex_3d.hex_41.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_refl
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Complex
open Ad3 Ad3.LR Ad3.K.GL2LocalData Ad3.K.GL2LocalData.WR
namespace GlobalTheory.CompanionTheory.GL2LocalData.RD
def del : GL (Fin 2) ℝ := dg2 (-1) 1
def cst (k : ℕ) (n : ℤ) : ℂ := I ^ (jj n) * (-I) ^ (2 * k - 1 + mm k n)
open GlobalTheory.CompanionTheory.TateR in

def negE : (ℝˣ × ℝˣ × ℝ) ≃ᵐ (ℝˣ × ℝˣ × ℝ) :=
  MeasurableEquiv.prodCongr (MeasurableEquiv.mulRight (-1 : ℝˣ)) (MeasurableEquiv.refl _)
def Star : Prop := ∀ k : ℕ, 3 ≤ k → ∀ n : ℤ, ∀ Φ Φ₂, IsPhi k n Φ Φ₂ → ∀ t : GL (Fin 2) ℝ,
  dW3R (sec k Φ) (emR t) = cst k n * sec k Φ (emR (del * t))
def Jv (y : Fin 2 → ℝ) : Fin 2 → ℝ := ![-y 1, y 0]
def sq (y : Fin 2 → ℝ) : ℝ := y 0 ^ 2 + y 1 ^ 2
def cols (a b : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a 0, b 0; a 1, b 1]
def fr (y : Fin 2 → ℝ) (D ρ : ℝ) : M22 := Matrix.of.symm (cols y ((D / sq y) • Jv y + ρ • y))
def Yc (y : Fin 2 → ℝ) : ℂ := (y 0 : ℂ) + I * (y 1 : ℂ)
def dotv (a b : Fin 2 → ℝ) : ℝ := a 0 * b 0 + a 1 * b 1
def gL (t : GL (Fin 2) ℝ) : GL (Fin 3) ℝ := w3R * emR (tinvR t)
def gR (t : GL (Fin 2) ℝ) : GL (Fin 3) ℝ := emR (del * t)
def Lin (n : ℤ) (t : GL (Fin 2) ℝ) (y : Fin 2 → ℝ) (E ρ : ℝ) : ℂ :=
  ∫ v : Fin 2 → ℝ, phi1 n (cols v ((E / sq y) • Jv y + ρ • y) * (tinvR t).val) *
    Complex.exp (2 * Real.pi * I * ((dotv (Jv y) v / E : ℝ) : ℂ))
def Pint (n : ℤ) (t : GL (Fin 2) ℝ) (y : Fin 2 → ℝ) (E : ℝ) : ℂ :=
  ∫ ρ : ℝ, Complex.exp (2 * Real.pi * I * (ρ : ℂ)) * Lin n t y E ρ
def Qfn (n : ℤ) (t : GL (Fin 2) ℝ) (y : Fin 2 → ℝ) (E ρ : ℝ) : ℂ :=
  phi1 n (cols ((1 / E) • Jv y) ((1 / sq y) • y - (ρ / E) • Jv y) * t.val)
def Qint (n : ℤ) (t : GL (Fin 2) ℝ) (y : Fin 2 → ℝ) (E : ℝ) : ℂ :=
  ∫ ρ : ℝ, Complex.exp (2 * Real.pi * I * (ρ : ℂ)) * Qfn n t y E ρ
end GlobalTheory.CompanionTheory.GL2LocalData.RD


