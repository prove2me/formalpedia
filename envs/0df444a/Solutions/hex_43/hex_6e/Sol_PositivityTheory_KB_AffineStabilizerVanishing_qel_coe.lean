-- Prove2me | solution 1 for PositivityTheory.KB.AffineStabilizerVanishing.qel_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:18:19.011808+00:00
-- url     : https://prove2.me/submissions/2e764de5-7fb4-4328-857e-ace14680fa45

import Definitions.hex_1b.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_PHeckeFormal
import Definitions.hex_97.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_PermMatrixMulApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.AffineStabilizerVanishing
open PositivityTheory.KB
variable {L : Type} [Field L] [NumberField L]
namespace PositivityTheory.KB.AffineStabilizerVanishing
theorem _root_.solution (N : ℕ) (π : 𝓞 L) (hπ : π ≠ 0) :
    ((qel L N π hπ : GK L N) : Matrix (Fin N) (Fin N) L) =
      diagonal fun i : Fin N => if (i : ℕ) = 0 then (π : L) else 1 := rfl
end PositivityTheory.KB.AffineStabilizerVanishing
