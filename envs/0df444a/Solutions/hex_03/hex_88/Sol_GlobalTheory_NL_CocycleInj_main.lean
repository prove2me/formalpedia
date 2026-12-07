-- Prove2me | solution 1 for GlobalTheory.NL.CocycleInj.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:18:48.151486+00:00
-- url     : https://prove2.me/submissions/f8b8f315-21fd-4458-9fa8-296619c63f93

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_19.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsXPowSmulMemWachModuleOfFrobeniusStatement
import Definitions.hex_6a.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemWachModuleOfXPowSmulFrobeniusGammaStatement
import Definitions.hex_d4.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemWachOfFrobeniusGamma
import Theorems.hex_cf.hex_39.Thm_GlobalTheory_T_exists_X_pow_smul_mem_wachModule_of_frobenius
import Theorems.hex_33.hex_fa.Thm_GlobalTheory_T_mem_wachModule_of_X_pow_smul_frobenius_gamma


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.CocycleInj
set_option maxHeartbeats 1000000
namespace GlobalTheory.NL.CocycleInj
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; let E := ((F l).E K s LL h).tie; ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ (M : ℕ) (m : W.DD T), W.φD T m - m ∈ invN W T (W.Q ^ M) → W.γ T m - m ∈ aN W T letπ → m ∈ W.N T := by
  intro D HW F l _ K s LL h W E T hT M m hy hz
  obtain ⟨a, ha⟩ := GlobalTheory.T.exists_X_pow_smul_mem_wachModule_of_frobenius D HW F l K s LL h T hT M m hy
  exact GlobalTheory.T.mem_wachModule_of_X_pow_smul_frobenius_gamma D HW F l K s LL h T hT M a m hy hz ha
end GlobalTheory.NL.CocycleInj
