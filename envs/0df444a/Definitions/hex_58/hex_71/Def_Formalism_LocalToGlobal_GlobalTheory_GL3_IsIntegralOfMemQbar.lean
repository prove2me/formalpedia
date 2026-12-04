-- Prove2me | Definitions.hex_58.hex_71.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsIntegralOfMemQbar
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL3_IsIntegralOfMemQbar
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T06:25:09.142387+00:00
-- url     : https://prove2.me/theorems/5871d183-5799-54a8-b766-18c2df265de5
-- title:
--   Is Integral Of Mem Qbar
-- statement:
--   Definitions and structural lemmas for Is Integral Of Mem Qbar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/IsIntegralOfMemQbar.lean

import Mathlib
import Definitions.hex_d1.hex_38.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_LinkEquationAllPlaces
import Definitions.hex_75.hex_7d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestB
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
def AlgCoef (D : D7) {N N' : ℕ} (G : VC D N N' → ℂ) : Prop :=
  ∃ M : IntermediateField ℚ ℂ, FiniteDimensional ℚ M ∧ CoefIn D G M
def ZeroAlg : Prop :=
  ∀ D : D7, ∀ cc : Ideal (𝓞 D.host.K), IsCurveIdeal D cc → ∀ δ : ℂ, IsDiscriminantTwelfthRootOfIdealLattice D cc δ →
    ∀ B : Base D cc δ, ∀ N N' : ℕ, Even N → Even N' → AlgCoef D (B.thZero N N')
def TransAlg : Prop :=
  ∀ D : D7, ∀ cc : Ideal (𝓞 D.host.K), IsCurveIdeal D cc → ∀ δ : ℂ, IsDiscriminantTwelfthRootOfIdealLattice D cc δ →
    ∀ (N N' : ℕ) (L₁ L₂ : Submodule (𝓞 D.host.E) (Fin N → D.host.E))
      (L₁' L₂' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)), admitted D N N' L₁ L₁' → admitted D N N' L₂ L₂' →
      ∀ G : VC D N N' → ℂ, G ∈ Th D (tor0 D cc δ) L₁ L₁' → AlgCoef D G →
        ∀ x ∈ La D (tor0 D cc δ) L₂ L₂', AlgCoef D (U D (tor0 D cc δ) x G)
def LinkVecCoef : Prop :=
  ∀ D : D7, ∀ cc : Ideal (𝓞 D.host.K), IsCurveIdeal D cc → ∀ δ : ℂ, IsDiscriminantTwelfthRootOfIdealLattice D cc δ →
    ∀ B : Base D cc δ, ∀ χ : IdE D → ℂ, IsChi D χ → TaylorCoeffsInNumberField D (B.eNat χ)
section Coef
variable {D : D7} {N N' : ℕ}
end Coef
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestB
end


