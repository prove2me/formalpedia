-- Prove2me | solution 1 for PositivityTheory.KB.AffineStabilizerVanishing.aff_toK_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:29:23.119988+00:00
-- url     : https://prove2.me/submissions/142deb6d-bc18-4ab1-ba8c-96fa3ccc5065

import Definitions.hex_1b.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_PHeckeFormal
import Definitions.hex_c2.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_Affine
import Theorems.hex_2b.hex_3d.Thm_PositivityTheory_KB_AffineStabilizerVanishing_aff_alg_inj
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
theorem _root_.solution (N : ℕ) : Function.Injective (toK L N) := by
  intro a b hab
  refine Matrix.GeneralLinearGroup.ext fun x y => aff_alg_inj ?_
  rw [← aff_toK_val, ← aff_toK_val, hab]
end PositivityTheory.KB.AffineStabilizerVanishing
