-- Prove2me | solution 1 for GlobalTheory.T.siegelWeilFree_of_congruent_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T17:06:41.083239+00:00
-- url     : https://prove2.me/submissions/9ba6dac0-1f28-4386-a279-7fef6f69b252

import Mathlib
import Definitions.hex_76.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelWeilFreeOfCongruentForm
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
import Definitions.hex_9e.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelWeilFreeOfCongruentFormStatement
import Theorems.hex_30.hex_24.Thm_GlobalTheory_CompanionTheory_WeilSiegel_Free_Iso_swFree_of_isometry


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → ∀ (g : GL (Fin M) E) (J' : Matrix (Fin M) (Fin M) E), J' = cT (σ : E →+* E) (g : Matrix (Fin M) (Fin M) E) * J * g → ∀ (n : ℕ) (T : Matrix (Fin n) (Fin n) E) (hT : ∀ a b, σ (T b a) = T a b), SWFree σ J' T hT → SWFree σ J T hT := by
  first | exact @GlobalTheory.CompanionTheory.WeilSiegel.Free.Iso.swFree_of_isometry | exact GlobalTheory.CompanionTheory.WeilSiegel.Free.Iso.swFree_of_isometry | (intros; apply GlobalTheory.CompanionTheory.WeilSiegel.Free.Iso.swFree_of_isometry <;> assumption)
end _root_.GlobalTheory.T
