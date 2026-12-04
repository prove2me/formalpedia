-- Prove2me | Definitions.hex_4e.hex_28.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageAtSplitPrime
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageAtSplitPrime
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T10:56:35.729688+00:00
-- url     : https://prove2.me/theorems/4e28011f-56ae-51e9-8e27-b1fc76508812
-- title:
--   Isometry Linkage At Split Prime
-- statement:
--   Definitions and structural lemmas for Isometry Linkage At Split Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/IsometryLinkageAtSplitPrime.lean

import Mathlib
import Definitions.hex_21.hex_a7.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PUnitBasis
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.GP
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.FrobeniusOrbits Classical
variable (D : D7)
def OO : Subring D.host.K := (algebraMap (𝓞 D.host.K) D.host.K).range
def LL : AddSubgroup D.host.E := (D.host.AA0 : Submodule (𝓞 D.host.E) D.host.E).toAddSubgroup
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.GP
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
def LinkIsoP : Prop := ∀ D : D7, IsoPExists D
def LinkBaseEx : Prop := ∀ D : D7, BaseExists D
def LinkSplitPrimeIsometry : Prop :=
  ∀ (D : D7) (C : ℝ), AdmittedStatements D →
    (∀ cc : Ideal (𝓞 D.host.K), IsCurveIdeal D cc → ∀ δ : ℂ, IsDiscriminantTwelfthRootOfIdealLattice D cc δ → per22 D (tor0 D cc δ)) →
    DiscrNe D →
    (∀ cc : Ideal (𝓞 D.host.K), IsCurveIdeal D cc → ∀ δ : ℂ, IsDiscriminantTwelfthRootOfIdealLattice D cc δ →
      ∀ B : Base D cc δ, ∀ χ, IsChi D χ → EigenvectorPacketProperties B C χ) →
    aux₃ D C
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
end


