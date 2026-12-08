-- Prove2me | solution 3 for PositivityTheory.KB.BlockInvariants.ext_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:00:58.209498+00:00
-- url     : https://prove2.me/submissions/5f7201bc-1dc7-4c32-9f9d-241b98e46a5c

import Definitions.hex_e5.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PadMHerm
import Definitions.hex_6e.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_SimplexCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
theorem solution {q : ℕ} (c : ℝ) (β : HS L N [⋀^Fin q]→L[ℝ] ℝ) (h : HS L N) :
    ext (c • β) h = c • ext β h := by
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
  | (try unfold ext; first | rfl | omega | ring | norm_num | simp_all | grind)
