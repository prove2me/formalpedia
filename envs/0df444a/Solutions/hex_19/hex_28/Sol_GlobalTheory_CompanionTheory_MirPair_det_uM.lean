-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MirPair.det_uM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:45:55.490213+00:00
-- url     : https://prove2.me/submissions/29b5df47-4ec8-4121-9e48-3790f0608e46

import Definitions.hex_a6.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShearGL
import Definitions.hex_f0.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicCoefficientTranslation
import Theorems.hex_2c.hex_77.Thm_GlobalTheory_CompanionTheory_MirPair_det_one_add_colMat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZSeg GlobalTheory.BZMir GlobalTheory.SplitWeil GlobalTheory.CompanionTheory.MirFourier GlobalTheory.CompanionTheory.BZOnto.PerpSmall ValuativeRel Zc
open scoped Topology
open GlobalTheory.CompanionTheory.MirPair
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MirPair
variable {k : Type} [Field k]
namespace GlobalTheory.CompanionTheory.MirPair
theorem _root_.solution (n : ℕ) (y : Fin n → k) :
    GeneralLinearGroup.det ((uM n y : Mir k n) : GL (Fin (n + 1)) k) = 1 := by
  ext
  rw [Matrix.GeneralLinearGroup.val_det_apply, Units.val_one]
  exact GlobalTheory.CompanionTheory.MirPair.det_one_add_colMat n y
end GlobalTheory.CompanionTheory.MirPair
