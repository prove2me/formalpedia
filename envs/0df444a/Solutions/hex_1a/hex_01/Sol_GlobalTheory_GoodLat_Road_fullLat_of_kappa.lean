-- Prove2me | solution 1 for GlobalTheory.GoodLat.Road.fullLat_of_kappa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:40:51.824751+00:00
-- url     : https://prove2.me/submissions/20742c48-2dbd-4bb9-ae24-5c785a11445e

import Mathlib
import Definitions.hex_7d.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspLatticeAnyLevel
import Definitions.hex_8e.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SupremumLattice
import Definitions.hex_45.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LMLatOfLIntegral
import Definitions.hex_dd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MLatAnyLevelOfFullLattice
import Theorems.hex_48.hex_c5.Thm_GlobalTheory_GoodLat_Road_lawsM_kapCore
import Theorems.hex_49.hex_c3.Thm_GlobalTheory_GoodLat_Road_wtA_eq
import Theorems.hex_ef.hex_05.Thm_GlobalTheory_GoodLat_Road_supLatticeFullAt_kapCore
import Theorems.hex_e5.hex_a9.Thm_Formalism_L2_Pj_isVal_valSet
import Theorems.hex_72.hex_38.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SupremumLattice_supIn_full_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodLat GlobalTheory.GoodLat.Road
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.IndefR.Arith Formalism.IndefR.FWT
open GlobalTheory.IndefiniteRowSideFullHecke.GoodBasisCentralIdempotents GlobalTheory.IndefiniteRowSideFullHecke.SupremumLattice
namespace GlobalTheory.GoodLat.Road
theorem _root_.solution (H : IntegralCuspFormsFullLattice) {D : D7} (T : Core D) (hT : LawsM T) {j : ℕ} (hj : InR D j)
    {w : WeightFamilies.Wt D j} (hw : IsKappa D j w) :
    FullLat (T.cuspA j (wtA w) w.n) (valSet (T.Q.Xo j) T.Q.c (algCls (T.Q.Xo j) T.Q.c)) fun la => isVal_valSet la := by
  have hn : Even D.R.nV := hw.1 ▸ w.n_even
  have h := H (kapRec D) (kapDef_kapRec D) hn (kapCore T) (lawsM_kapCore hT) j hj
  have h' := (supLatticeFullAt_kapCore T j _ _).1 h
  rw [wtA_eq hj hw hn] at h'
  have h'' : SupLatticeFullAt T j (wtA w) w.n := by rw [hw.1]; exact h'
  exact (supIn_full_iff _ _ _).1 h''
end GlobalTheory.GoodLat.Road
