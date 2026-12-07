-- Prove2me | Definitions.hex_04.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceDeterminantsWittLeviFactor
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceDeterminantsWittLeviFactor
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-07T21:00:51.010399+00:00
-- url     : https://prove2.me/theorems/046807e8-1374-5dae-bbfc-9611192d96b9
-- title:
--   Split Place Determinants Witt Levi Factor
-- statement:
--   Definitions and structural lemmas for Split Place Determinants Witt Levi Factor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitPlaceDeterminantsWittLeviFactor.lean

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_29.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjWeilDatumViaAdjointExchangedPair
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_a4.hex_db.Thm_GlobalTheory_AdjLawPf_mt_inv_mul
import Theorems.hex_a8.hex_d5.Thm_GlobalTheory_AdjLawPf_mt_mul_inv
import Theorems.hex_63.hex_b8.Thm_GlobalTheory_BesselChar_Unip_inv
import Theorems.hex_ba.hex_ed.Thm_GlobalTheory_BesselChar_mt_inv_mul
import Theorems.hex_97.hex_dd.Thm_GlobalTheory_BesselChar_mt_mul_inv
import Theorems.hex_a9.hex_0a.Thm_GlobalTheory_MixModel_mt_inv_mul
import Theorems.hex_70.hex_fb.Thm_GlobalTheory_MixModel_mt_mul_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
namespace GlobalTheory.SplitLeviDet
variable {D : D7}
def locU (e : AE D) (h : e * e = e) (t : (AE D)ˣ) : (AE D)ˣ where
  val := e * t + (1 - e)
  inv := e * ↑t⁻¹ + (1 - e)
  val_inv := by
    have htu : (t : AE D) * ↑t⁻¹ = 1 := t.mul_inv
    linear_combination e * htu + ((t : AE D) * ↑t⁻¹ - t - ↑t⁻¹ + 1) * h
  inv_val := by
    have htu : (↑t⁻¹ : AE D) * t = 1 := t.inv_mul
    linear_combination e * htu + ((↑t⁻¹ : AE D) * t - ↑t⁻¹ - t + 1) * h
def detU (V : HSp D) (g : GA D V) : (AE D)ˣ where
  val := (mt V g).det
  inv := (mt V g⁻¹).det
  val_inv := by rw [← Matrix.det_mul, GlobalTheory.MixModel.mt_mul_inv, Matrix.det_one]
  inv_val := by rw [← Matrix.det_mul, GlobalTheory.MixModel.mt_inv_mul, Matrix.det_one]
end GlobalTheory.SplitLeviDet
open GlobalTheory.SplitLeviDet


