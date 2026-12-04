-- Prove2me | Definitions.hex_4b.hex_26.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgTrans
-- name    : Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgTrans
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T12:40:57.733682+00:00
-- url     : https://prove2.me/theorems/4b26384a-c5e0-5012-922a-5c47a89bdec3
-- title:
--   Alg Trans
-- statement:
--   Definitions and structural lemmas for Alg Trans, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AlgTrans.lean

import Definitions.hex_48.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_KerTransAll
import Definitions.hex_83.hex_f9.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FourthTensorThetaEqKernel
import Definitions.hex_40.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_QuasiPeriodConstUnique
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_73.hex_9c.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TopsChoicePartA
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Classical
open Formalism.L2.Th1.H (taylorMv tens4 kernel4 alphaQ stdH matH)
def PeriodPairTranscendence (L : PeriodPair) (ω₀ : ℂ) : Prop :=
  ∀ s : ℂ, (∃ N : ℕ, 0 < N ∧ (N : ℂ) * s ∈ L.lattice) →
    ∃ M : IntermediateField ℚ ℂ, FiniteDimensional ℚ M ∧
      CoefIn1 (Formalism.L2.Th1.F.opU L s (Formalism.L2.Th1.F.th0 L (ω₀ / 2))) M
def PeriodTranscendenceAllLattices : Prop :=
  ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Ker.Base D cc δ),
    Formalism.MainNotions.TaylorLogMetric.IsCurveIdeal D cc → Formalism.MainNotions.TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ → PeriodPairTranscendence B.L B.ω₀
namespace AlgP
section OneVar
variable {W : Type} [Fintype W] [DecidableEq W]
end OneVar
section Main
open Formalism.L2.Th1.H (imgLat pow4 stdLat relIdx altE IsReps dualLat)
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
end Main
end AlgP
end Formalism.L2.KerInert


