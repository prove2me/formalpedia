-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSiegel.Free.CoverS.unitVecs_subset_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:47:52.250949+00:00
-- url     : https://prove2.me/submissions/1e2614ae-93d6-4fed-822f-f728dad469b2

import Mathlib
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
import Definitions.hex_32.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyAlgHomOfNotIsField
import Definitions.hex_6d.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DoublingNormDetSplitPlaceLatticeIntersection
import Definitions.hex_e7.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormEqInv
import Definitions.hex_cb.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitLocalCompactCoverByUnits
import Theorems.hex_70.hex_05.Thm_GlobalTheory_CompanionTheory_WeilSiegel_Free_CoverS_free_of_comp_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.Free.CoverS
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU NumberField IsDedekindDomain
open scoped TensorProduct NNReal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {v : HeightOneSpectrum (𝓞 F)} {M : ℕ}
namespace GlobalTheory.CompanionTheory.WeilSiegel.Free.CoverS
theorem _root_.solution (h : IsCMExt F E σ) (τ : E →ₐ[F] Fv F v) :
    unitVecs (M := M) σ τ ⊆ {X | LinearIndependent (Fv F v ⊗[F] E) X} := by
  rintro X ⟨h1, h2⟩
  refine free_of_comp_ne_zero h τ (fun e => ?_) (fun e => ?_)
  · rw [e, norm_zero] at h1; exact zero_ne_one h1
  · rw [e, norm_zero] at h2; exact zero_ne_one h2
end GlobalTheory.CompanionTheory.WeilSiegel.Free.CoverS
