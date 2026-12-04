-- Prove2me | Definitions.hex_49.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BlockShape
-- name    : Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BlockShape
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T11:36:03.692255+00:00
-- url     : https://prove2.me/theorems/49f726c5-0b1a-5acf-880c-c3d11ef79bbd
-- title:
--   Block Shape
-- statement:
--   Definitions and structural lemmas for Block Shape, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/BlockShape.lean

import Mathlib
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_49.hex_70.Def_Formalism_ThetaSupremumBounds_StatementE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
namespace Formalism.L2.Ker.Shape
open Formalism.BasicNotions Formalism.L2.Ker Formalism.L2.DIV Formalism.L2.Col
section Alg
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {a b : ℕ}
def jetCoef (m : DVar ι a b →₀ ℕ) : MvPolynomial ((ι × Fin b × Fin b) ⊕ DVar ι a b) K →ₗ[K] Pol K ι b :=
  jetLin (fun m' => if m' = m then (1 : K) else 0)
def dPart (s : ((ι × Fin b × Fin b) ⊕ DVar ι a b) →₀ ℕ) : DVar ι a b →₀ ℕ :=
  s.comapDomain Sum.inr Sum.inr_injective.injOn
end Alg
section Scale
variable {ι : Type} [Fintype ι] {a b : ℕ}
end Scale
section Lift
end Lift
section Base
variable {X : Fields} (A : Amb X) {a b : ℕ} (Sall SB : Finset (HeightOneSpectrum (𝓞 X.E))) (D : ℕ)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (mU : HeightOneSpectrum (𝓞 X.E) → X.Kˣ) (mI : SB → X.E → X.K)
  (lam : X.Tau → DomWeight a) (lam' : X.Tau → DomWeight b) (n : X.Tau → ℕ)
  (N : Submodule (𝓞 X.E) (Sp X.E a)) (fr : Frs X.E a SB) (N' : Submodule (𝓞 X.E) (Sp X.E b)) (fr' : Frs X.E b SB)
  (c : ℕ) (x : HomE X.E a b)
def unitSc : ℂ := ((Real.sqrt (Real.pi * A.sc) : ℝ) : ℂ)
def thUnit : VCx X.Tau a b → ℂ := fun u => A.thInd Sall N N' c x ((unitSc A)⁻¹ • u)
def lamUnit (τ : X.Tau) : ℂ := A.cD τ * unitSc A
def cUnit (m : DVar X.Tau a b →₀ ℕ) : ℂ := derivAt0 (thUnit A Sall N N' c x) m / (Formalism.DimensionVariation.mfact (⇑m) : ℂ)
def kapBase : ℂ :=
  A.σ₀ (muInvDet sel SB mU mI N fr * (muInvDet sel SB mU mI N' fr')⁻¹) * (A.chiF a b N N')⁻¹
def rcBase (m : DVar X.Tau a b →₀ ℕ) : Pol ℂ X.Tau a →ₗ[ℂ] Pol ℂ X.Tau b :=
  kapBase A SB sel mU mI N fr N' fr' •
    (jetCoef m ∘ₗ (subD ℂ X.Tau a b).toLinearMap ∘ₗ LinearMap.mulRight ℂ (∏ τ, frDet ℂ a τ ^ n τ))
end Base
end Formalism.L2.Ker.Shape


