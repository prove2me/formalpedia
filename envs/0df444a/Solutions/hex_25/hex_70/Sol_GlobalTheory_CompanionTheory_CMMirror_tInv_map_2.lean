-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.CMMirror.tInv_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T18:45:33.23347+00:00
-- url     : https://prove2.me/submissions/a1887779-41b5-46d6-84c0-97674dcaf319

import Mathlib
import Definitions.hex_a5.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_DictInf
import Definitions.hex_bc.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantMultiplierMirabolic
import Theorems.hex_d6.hex_ed.Thm_GlobalTheory_CompanionTheory_CMMirror_tInv_coe
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CMMirror
open Matrix PositivityTheory.RgEis
open scoped NumberField.AdeleRing
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
variable {R R' : Type} [CommRing R] [CommRing R'] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.CMMirror
theorem _root_.solution (f : R →+* R') (g : GL ι R) :
    tInv (Matrix.GeneralLinearGroup.map f g) = Matrix.GeneralLinearGroup.map f (tInv g) := by
  ext r c
  rw [tInv_coe, ← map_inv, Matrix.transpose_apply, Matrix.GeneralLinearGroup.map_apply,
    Matrix.GeneralLinearGroup.map_apply, tInv_coe, Matrix.transpose_apply]
end GlobalTheory.CompanionTheory.CMMirror
