-- Prove2me | solution 1 for PositivityTheory.KB.AffineStabilizerVanishing.aff_toK_stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:29:24.384316+00:00
-- url     : https://prove2.me/submissions/88468134-e04d-4dfc-b86e-9e06ce5a3206

import Definitions.hex_1b.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_PHeckeFormal
import Definitions.hex_c2.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_Affine
import Theorems.hex_23.hex_3d.Thm_PositivityTheory_KB_AffineStabilizerVanishing_aff_toK_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.AffineStabilizerVanishing
open PositivityTheory.KB
variable {L : Type} [Field L] [NumberField L]
namespace PositivityTheory.KB.AffineStabilizerVanishing
theorem _root_.solution (n N : ℕ) (h : n ≤ N) (c : Gm L n) :
    toK L N (stab (𝓞 L) n N h c) = stab L n N h (toK L n c) := by
  refine Matrix.GeneralLinearGroup.ext fun a b => ?_
  rw [aff_toK_val, stab_apply, stab_apply]
  split_ifs <;> simp [aff_toK_val]
end PositivityTheory.KB.AffineStabilizerVanishing
