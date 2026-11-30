-- Prove2me | Definitions.hex_3a.hex_4f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DoubleBoundAndExtensionOfSmooth
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_DoubleBoundAndExtensionOfSmooth
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:43:42.681091+00:00
-- url     : https://prove2.me/theorems/3a4f0371-43f0-59e6-b8e2-9d6452f31c4e
-- title:
--   Double Bound And Extension Of Smooth
-- statement:
--   Definitions and structural lemmas for Double Bound And Extension Of Smooth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/DoubleBoundAndExtensionOfSmooth.lean

import Definitions.hex_82.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselBoundFamilyOfDoubleCoset
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
namespace Formalism.MainNotions.DoubleDerivativeSmoothness
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.BridgeLemma₄
section Side
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp]
def FI (z : Fin (2 * r + k + 1) → ℂ) (c : ℂ) (π : Mx k r → (Wp →L[ℂ] Wp)) (σ : Mx k r → (H →L[ℂ] H))
    (u v : H) : Mt k r × Mt k r → (Wp →L[ℂ] Wp) := fun p =>
  (⟪v, σ (Matrix.of p.1 * Matrix.of p.2) u⟫_ℂ * star (psi k r z c (Matrix.of p.2))) • π (Matrix.of p.1)⁻¹
def DDSmoothAt (σ : Mx k r → (H →L[ℂ] H)) (w0 : H) : Prop :=
  ∀ u ∈ DDsp σ w0, u ∈ smoothVecs (k := k) (r := r) σ
def KZeroAt (z : Fin (2 * r + k + 1) → ℂ) (c : ℂ) (π : Mx k r → (Wp →L[ℂ] Wp)) (σ : Mx k r → (H →L[ℂ] H)) :
    Prop :=
  ∀ B : H → Wp, IsBesselMapSm z (psi k r z c) σ π B → (∀ v : H, IsKFinHpk (k := k) (r := r) σ v → B v = 0) →
    ∀ w ∈ smoothVecs (k := k) (r := r) σ, B w = 0
def ExtDDAt (z : Fin (2 * r + k + 1) → ℂ) (c : ℂ) (π : Mx k r → (Wp →L[ℂ] Wp)) (μW μN : Measure (Mt k r))
    (σ : Mx k r → (H →L[ℂ] H)) (w0 : H) : Prop :=
  ∀ u ∈ DDsp σ w0, ∀ v ∈ DDsp σ w0, Integrable (FI z c π σ u v) (μW.prod μN) ∧
    ∀ B : H → Wp, IsBesselMapSm z (psi k r z c) σ π B →
      (∀ v' : H, IsKFinHpk (k := k) (r := r) σ v' →
        ∫ p, FI z c π σ u v' p ∂(μW.prod μN) = (innerSL ℂ (B v')).smulRight (B u)) →
      ∫ p, FI z c π σ u v p ∂(μW.prod μN) = (innerSL ℂ (B v)).smulRight (B u)
end Side
def DDSteps (D : D7) (Ch Cg Cq : ℝ) : Prop :=
  ∀ (L : LocBessel D.R.k D.R.rS) (lam0 μ : Fin (2 * D.R.rS + D.R.k + 1) → ℝ) (ka b κ : ℝ)
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Mx D.R.k D.R.rS → (H →L[ℂ] H)) (μG νq νq' : Measure (Mt D.R.k D.R.rS)) (w0 : H),
    NearbyChamberParameters D Ch Cg Cq L lam0 μ ka b κ → IsDSHpk D.R.k D.R.rS L.ε μ σ → IsLowUnitH D.R.k D.R.rS L.ε μ σ w0 →
    IsHaarOn (UH (Hpk D.R.k D.R.rS)) μG → IsQuotMeas μG (muSof L.μW L.μN) νq → IsQuotMeas μG (muSof L.μW' L.μN) νq' →
      DDSmoothAt σ w0 ∧ (ExtDDAt L.z L.c L.π L.μW L.μN σ w0 ∧ KZeroAt L.z L.c L.π σ) ∧
        (ExtDDAt L.z' L.c L.π' L.μW' L.μN σ w0 ∧ KZeroAt L.z' L.c L.π' σ)
end Formalism.MainNotions.DoubleDerivativeSmoothness


