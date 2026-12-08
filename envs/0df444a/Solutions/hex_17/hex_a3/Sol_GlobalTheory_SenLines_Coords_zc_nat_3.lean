-- Prove2me | solution 3 for GlobalTheory.SenLines.Coords.zc_nat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:19:14.082846+00:00
-- url     : https://prove2.me/submissions/0278f4f4-79c3-4711-a6fa-16509582c422

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_ba.hex_1e.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DiagonalQuotientEigen
import Definitions.hex_97.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompletionLines
import Definitions.hex_a0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffEqOfApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.SenLines GlobalTheory.IndefiniteRowSideFullHecke.DiagonalQuotientEigen
open GlobalTheory GlobalTheory.SenLines GlobalTheory.SenLines.Coords
variable {F M : Type} [Field F] [AddCommGroup M] [Module F M]
theorem solution (c : F⟦X⟧) (n : ℕ) : zc c n = coeff n c := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold coeff; first | rfl | omega | ring | norm_num | simp_all | grind)
