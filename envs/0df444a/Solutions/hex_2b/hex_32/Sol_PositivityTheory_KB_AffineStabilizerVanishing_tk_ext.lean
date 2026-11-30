-- Prove2me | solution 1 for PositivityTheory.KB.AffineStabilizerVanishing.tk_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:28:54.597588+00:00
-- url     : https://prove2.me/submissions/77f992cb-c526-44e5-bfaa-cbca60df6444

import Definitions.hex_09.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_EvFinsetSum
import Definitions.hex_bc.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_TkFcPzTop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.AffineStabilizerVanishing
open PositivityTheory.KB
variable {Y : Type}
namespace PositivityTheory.KB.AffineStabilizerVanishing
theorem _root_.solution {m : ℕ} (y : Fin (m + 1) → Y) : tk (m + 1) (ext y) = y := by
  funext j
  simp only [tk, ext]
  congr 1
  ext
  simp only
  omega
end PositivityTheory.KB.AffineStabilizerVanishing
