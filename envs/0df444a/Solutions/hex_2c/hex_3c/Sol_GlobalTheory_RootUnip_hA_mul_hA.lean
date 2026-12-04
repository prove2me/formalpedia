-- Prove2me | solution 1 for GlobalTheory.RootUnip.hA_mul_hA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:27:34.750583+00:00
-- url     : https://prove2.me/submissions/d889aae4-d9c0-4d06-9822-f88b473330d1

import Mathlib
import Definitions.hex_3a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselDatumAuxiliaryVectorOrthogonalImage
import Definitions.hex_91.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousUnitaryRootExchangeMap
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_RootUnip_hA_smul_self
import Theorems.hex_9b.hex_26.Thm_GlobalTheory_BesselCompare_hA_add
import Theorems.hex_80.hex_70.Thm_GlobalTheory_BesselCompare_hA_smul
import Theorems.hex_e3.hex_fb.Thm_GlobalTheory_BesselCompare_hA_smul_right
import Theorems.hex_9b.hex_60.Thm_GlobalTheory_RootExch_hA_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.BesselData GlobalTheory.RootExch
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RootUnip
open GlobalTheory.BesselCompare (hA_add hA_smul hA_smul_right)
variable {D : D7} {B : HSp D}
variable {η : AE D} (hη : η * cA D η = 0) {v y : Fin B.rank → AE D} (hy : η • y = y) (hv : hA B v y = 0)
include hη hy
namespace GlobalTheory.RootUnip
theorem _root_.solution (x x' : Fin B.rank → AE D) : hA B x y * hA B y x' = 0 := by
  rw [← hA_smul, hA_smul_self hη hy, hA_zero]
end GlobalTheory.RootUnip
