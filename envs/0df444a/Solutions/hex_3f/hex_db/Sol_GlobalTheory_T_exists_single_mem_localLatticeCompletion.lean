-- Prove2me | solution 1 for GlobalTheory.T.exists_single_mem_localLatticeCompletion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:44:37.8469+00:00
-- url     : https://prove2.me/submissions/3969f23f-d06c-4b9c-878f-9547f97bcf7e

import Mathlib
import Definitions.hex_88.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingleMemLocalLatticeCompletion
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_85.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingleMemLocalLatticeCompletionStatement
import Theorems.hex_d5.hex_7f.Thm_GlobalTheory_AdelicU_exists_single_mem_latLoc
import Theorems.hex_42.hex_f7.Thm_GlobalTheory_LocalLatticeIntegral_exists_single_mem_latLoc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain GlobalTheory.AdelicU Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ} (L : Submodule (𝓞 E) (Fin n → E)) [Submodule.IsLattice E L] (v : HeightOneSpectrum (𝓞 F)), ∃ c : Fv F v, c ≠ 0 ∧ ∀ i : Fin n, (Pi.single i (c ⊗ₜ[F] (1 : E)) : Fin n → Fv F v ⊗[F] E) ∈ latLoc F L v := by
  first | exact @GlobalTheory.AdelicU.exists_single_mem_latLoc | exact GlobalTheory.AdelicU.exists_single_mem_latLoc | (intros; apply GlobalTheory.AdelicU.exists_single_mem_latLoc <;> assumption)
end _root_.GlobalTheory.T
