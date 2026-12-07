-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ParCocompact.exists_leviOne_subgroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:21:35.201212+00:00
-- url     : https://prove2.me/submissions/10025769-2cce-441f-8a5c-fbb329782b59

import Mathlib
import Definitions.hex_3e.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipMinSubsetMinParOne
import Definitions.hex_88.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviParabolicIntersectionClosed
import Theorems.hex_fc.hex_77.Thm_GlobalTheory_CompanionTheory_ParCocompact_LeviOne_one_mem_minParOne
import Theorems.hex_37.hex_64.Thm_GlobalTheory_CompanionTheory_ParCocompact_LeviOne_mul_mem_levi
import Theorems.hex_d2.hex_3d.Thm_GlobalTheory_CompanionTheory_ParCocompact_LeviOne_inv_mem
import Theorems.hex_52.hex_a7.Thm_GlobalTheory_CompanionTheory_ParCocompact_LeviOne_isClosed_leviMin
import Theorems.hex_1b.hex_fd.Thm_GlobalTheory_CompanionTheory_ParCocompact_minParOne_props
import Theorems.hex_45.hex_9e.Thm_PositivityTheory_ThKR_one_mem_leviMin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov
  GlobalTheory.CompanionTheory.ParCocompact
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
open GlobalTheory.CompanionTheory.ParCocompact.LeviOne
namespace GlobalTheory.CompanionTheory.ParCocompact
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (r : ℕ) (X Y : Matrix (Fin n) (Fin r) E), IsWittFrame σ J X Y → ∃ L : Subgroup (GAd σ J), (L : Set (GAd σ J)) = leviMin σ J X Y ∩ minParOne σ J X ∧ IsClosed (L : Set (GAd σ J)) := by
  intro F E _ _ _ _ _ σ h n J hJ r X Y hW
  refine ⟨{ carrier := leviMin σ J X Y ∩ minParOne σ J X
            mul_mem' := fun {a b} ha hb => ⟨mul_mem_levi ha.1 hb.1, (minParOne_props h hJ hW).2 a ha.2 b hb.2⟩
            one_mem' := ⟨one_mem_leviMin σ J X Y, one_mem_minParOne⟩
            inv_mem' := fun {a} ha => inv_mem h hJ hW ha.1 ha.2 }, rfl, ?_⟩
  exact (isClosed_leviMin h hJ hW).inter (minParOne_props h hJ hW).1
end GlobalTheory.CompanionTheory.ParCocompact
