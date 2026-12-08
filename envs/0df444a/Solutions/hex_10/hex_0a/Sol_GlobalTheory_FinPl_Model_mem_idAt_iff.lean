-- Prove2me | solution 1 for GlobalTheory.FinPl.Model.mem_idAt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T00:01:56.796574+00:00
-- url     : https://prove2.me/submissions/a3c7b49e-4585-4dde-95f7-bc61a848d1c2

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_35.hex_87.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsInertPlOfInertOff
import Definitions.hex_1b.hex_38.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SingleMemIdAt
import Theorems.hex_27.hex_ca.Thm_GlobalTheory_FinPl_Model_eq_single
import Theorems.hex_5b.hex_98.Thm_GlobalTheory_FinPl_Model_compAt_eq
import Theorems.hex_df.hex_56.Thm_GlobalTheory_FinPl_Model_single_mem_idAt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_91.hex_70.Thm_GlobalTheory_AdelicU_Supp_singleTens_mul
import Theorems.hex_48.hex_3b.Thm_GlobalTheory_AdelicU_Supp_singleTens_one
import Theorems.hex_cf.hex_0b.Thm_GlobalTheory_CMVal_SuppAt_eq_single
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.Model
open GlobalTheory.AdelicU GlobalTheory.AdelicU.Supp
variable {D : D7}
attribute [local instance] GlobalTheory.FinPl.Model.relAt
attribute [local instance] GlobalTheory.FinPl.Model.locAt
namespace GlobalTheory.FinPl.Model
theorem _root_.solution {v : Pl D} {a : AE D} :
    a ∈ idAt D (· = v) ↔ algebraMap (AF D.host.F) (AE D) (placeIdem v) * a = a := by
  rw [← singleTens_one, singleTens_mul, one_mul, ← compAt_eq]
  exact ⟨fun h => (eq_single h).symm, fun h => h ▸ single_mem_idAt v _⟩
end GlobalTheory.FinPl.Model
