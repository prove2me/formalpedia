-- Prove2me | Definitions.hex_fc.hex_2e.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ConjugateTorsionPointExists
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL3_ConjugateTorsionPointExists
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T10:15:28.137368+00:00
-- url     : https://prove2.me/theorems/fc2e5f10-1731-529c-88af-645cc851dd86
-- title:
--   Conjugate Torsion Point Exists
-- statement:
--   Definitions and structural lemmas for Conjugate Torsion Point Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/ConjugateTorsionPointExists.lean

import Mathlib
import Definitions.hex_9f.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestA
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical Formalism.MainNotions
def ThMeanIn (D : D7) : Prop :=
  ∀ (cc : Ideal (𝓞 D.host.K)) (δ : ℂ), IsCurveIdeal D cc → IsDiscriminantTwelfthRootOfIdealLattice D cc δ →
    ∀ (M : IntermediateField ℚ ℂ) [NumberField M], DataIn D (tor0 D cc δ) M →
    ∀ G : (M →ₐ[ℚ] ℂ) → ℂ → ℂ, (∀ ρ, GL3Theta.IsTheta0 D.host.d (lamConj M ρ (lamOf D cc δ)) (G ρ)) →
      (∑ ρ : M →ₐ[ℚ] ℂ, Real.log (GL3Theta.normSq1 (lamConj M ρ (lamOf D cc δ)) (G ρ))) / (Module.finrank ℚ M : ℝ) ≤
        (1 / 2) * (Real.log (Real.sqrt D.host.d) - Real.eulerMascheroniConstant + logDerivativeAtOne D)
def ThetaConjugation (D : D7) : Prop :=
  ∀ (cc : Ideal (𝓞 D.host.K)), IsCurveIdeal D cc → ∀ δ : ℂ, IsDiscriminantTwelfthRootOfIdealLattice D cc δ →
    ∀ (M : IntermediateField ℚ ℂ) [NumberField M], DataIn D (tor0 D cc δ) M → ∀ (ρ : M →ₐ[ℚ] ℂ) (t0 : ℂ),
      GL3Theta.IsTwoTorsionPointUnkilled D (lamConj M ρ (lamOf D cc δ)) t0 →
        GL3Theta.IsTheta0 D.host.d (lamConj M ρ (lamOf D cc δ)) (GL3Theta.th0 (lamConj M ρ (lamOf D cc δ)) t0)
def ConjugateTorsionPointExists (D : D7) : Prop :=
  ∀ (cc : Ideal (𝓞 D.host.K)), IsCurveIdeal D cc → ∀ δ : ℂ, IsDiscriminantTwelfthRootOfIdealLattice D cc δ →
    ∀ (M : IntermediateField ℚ ℂ) [NumberField M], DataIn D (tor0 D cc δ) M → ∀ ρ : M →ₐ[ℚ] ℂ,
      ∃ t0, GL3Theta.IsTwoTorsionPointUnkilled D (lamConj M ρ (lamOf D cc δ)) t0
def SqrtDGammaLeLogV (D : D7) : Prop :=
  Real.log (Real.sqrt D.host.d) - Real.eulerMascheroniConstant ≤ Real.log D.host.v
def LinkMeanE : Prop :=
  ∀ D : D7, StandardLatticesGL3.useNorm D → ThMeanIn D →
    ∀ (cc : Ideal (𝓞 D.host.K)), IsCurveIdeal D cc → ∀ δ : ℂ, IsDiscriminantTwelfthRootOfIdealLattice D cc δ →
      ∀ (B : Base D cc δ) (χ : IdE D → ℂ), StandardLatticesGL3.natTie D cc δ (B.eNat χ) →
        ∀ C : ℝ, 1 / 2 ≤ C → ThetaMeanBound D (tor0 D cc δ) C (B.eNat χ)
def LinkConjE : Prop :=
  ∀ D : D7, StandardLatticesGL3.useNorm D →
    ∀ (cc : Ideal (𝓞 D.host.K)), IsCurveIdeal D cc → ∀ δ : ℂ, IsDiscriminantTwelfthRootOfIdealLattice D cc δ →
      ∀ (B : Base D cc δ) (χ : IdE D → ℂ), StandardLatticesGL3.natTie D cc δ (B.eNat χ) → ThetaNormConjugateIndependent D (tor0 D cc δ) (B.eNat χ)
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestA
end


