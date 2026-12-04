-- Prove2me | solution 1 for P2M_Formalism_L2_KerInert_K1_simeq_refl__fef3435b132c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T16:55:48.71833+00:00
-- url     : https://prove2.me/submissions/a7964e18-6205-414a-81c1-0c5c83a98a40

import Definitions.hex_8d.hex_42.Def_Formalism_LocalToGlobal_InertKernelTheory_FirstKernelGeneratorOfOrthogonal
import Definitions.hex_5e.hex_cf.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ExpSeries
import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_d2.hex_fe.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_LogarithmEquivalence
import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_b9.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ConstantCoeffFormalSum
import Theorems.hex_38.hex_6a.Thm_P2M_Formalism_L2_KerInert_K1_expS_zero__e19a1d9684e1
import Theorems.hex_de.hex_0e.Thm_Formalism_L2_KerInert_K1_inParam_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.K1
open Formalism.MainNotions.FormalGroupSystem
variable {p : ℕ} [Fact p.Prime]
namespace Formalism.L2.KerInert.K1
theorem _root_.solution {ι : Type} [Finite ι] (f : MvPowerSeries ι (K0 p)) : Simeq p f f := by
  refine ⟨by rw [sub_self, map_zero], 0, map_zero _, ?_⟩
  rw [sub_self, inParam_zero, expS_zero', map_zero, add_zero]
end Formalism.L2.KerInert.K1
