-- Prove2me | solution 1 for GlobalTheory.T.tensor_involution_involutive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:05:08.741183+00:00
-- url     : https://prove2.me/submissions/9b18466b-56dd-43f9-8290-d96c4cdd7eb6

import Mathlib
import Definitions.hex_00.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorInvolutionInvolutive
import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_1e.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorInvolutionInvolutiveStatement
import Theorems.hex_17.hex_ac.Thm_GlobalTheory_CompanionTheory_SaGen_sigR_sigR_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (K : Type) [Field K] [Algebra F K] (t : K ⊗[F] E), sigR K σ (sigR K σ t) = t := by
  first | exact @GlobalTheory.CompanionTheory.SaGen.sigR_sigR_eq | exact GlobalTheory.CompanionTheory.SaGen.sigR_sigR_eq | (intros; apply GlobalTheory.CompanionTheory.SaGen.sigR_sigR_eq <;> assumption)
end _root_.GlobalTheory.T
