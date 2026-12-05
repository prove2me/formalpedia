-- Prove2me | solution 1 for GlobalTheory.T.wachLetterRing_frobenius_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:05:49.686306+00:00
-- url     : https://prove2.me/submissions/59dfdb7f-27f9-404f-aad3-4a9d4762f09d

import Mathlib
import Definitions.hex_8d.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLetterRingFrobeniusDecomposition
import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_f5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLetterRingFrobeniusDecompositionStatement
import Theorems.hex_e5.hex_42.Thm_GlobalTheory_NL_PhiDec_phi_dec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; ∀ a : AA K LL, ∃ c : Fin l → AA K LL, a = ∑ j : Fin l, (fun _ => ((1 : PowerSeries ↥(OL LL)) + PowerSeries.X) ^ (j : ℕ) : AA K LL) * W.φA (c j) := by
  first | exact @GlobalTheory.NL.PhiDec.phi_dec | exact GlobalTheory.NL.PhiDec.phi_dec | (intros; apply GlobalTheory.NL.PhiDec.phi_dec <;> assumption)
