-- Prove2me | Definitions.hex_77.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_LiftMul
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_LiftMul
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T13:45:53.223668+00:00
-- url     : https://prove2.me/theorems/77aa3f6a-924b-550e-979b-37c68318b779
-- title:
--   Lift Mul
-- statement:
--   Definitions and structural lemmas for Lift Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PoleLengthBound/LiftMul.lean

import Definitions.hex_81.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_LeOrdASmulOsK
import Definitions.hex_e0.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseOrderBound_CompositionalInverseSymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps Finset.HasAntidiagonal
namespace PI.PoleLengthCount
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
section
variable {G : GlobalFamilyData X ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)} (Q : LocalPointData G la)
def IntD (G : GlobalFamilyData X ka wL wF) (la : HeightOneSpectrum (𝓞 B.KO)) (f : Lw X la G.w) : Prop :=
  ∀ γ : Idx D j G.N →₀ ℕ, ∃ g : ↥(Frac0 X la G.w), (g : Lw X la G.w) = hasse X la G.w γ f ∧
    ∀ ζ : PtsG G la, 0 ≤ ord (unifO X la G.N) ζ (toOsK X la G.w g)
variable {Q}
end
end PI.PoleLengthCount


