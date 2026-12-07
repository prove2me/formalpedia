-- Prove2me | solution 1 for P2M_GlobalTheory_BKGal_JumpConst_cD__Dp_fac385ee916a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:21:17.981892+00:00
-- url     : https://prove2.me/submissions/d32acbc9-6a18-4bd3-b1ab-7ef79e42d262

import Mathlib
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZAEqAlgebraMapPt
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_16.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffDeRhamPlusActionConstantsGaloisComm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0e.hex_70.Thm_P2M_GlobalTheory_MemLoc_ActLaws__D_alg_725fcb1a1533


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.JumpConst
variable {l : ℕ} [hl : Fact l.Prime]
variable (O : Type) [CommRing O] [Algebra ℤ_[l] O]
variable {O}
namespace GlobalTheory.BKGal.JumpConst
theorem _root_.solution {Pl : LocPrime l} {AI : LocAinf l Pl} (Td : LocTied l Pl AI) (g : GQ l) (b : Per.BdRp l) :
    GlobalTheory.BKGal.JumpDR.cD Td (Per.σDp g b) = Pl.actQdR g (GlobalTheory.BKGal.JumpDR.cD Td b) := by
  apply Td.eD.injective
  rw [Td.actD]
  change Td.eD (Td.eD.symm (algebraMap (Per.BdRp l) (Per.BdR l) (Per.σDp g b))) =
    Per.σD g (Td.eD (Td.eD.symm (algebraMap (Per.BdRp l) (Per.BdR l) b)))
  rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  exact (GlobalTheory.MemLoc.ActLaws.σD_alg g b).symm
end GlobalTheory.BKGal.JumpConst
