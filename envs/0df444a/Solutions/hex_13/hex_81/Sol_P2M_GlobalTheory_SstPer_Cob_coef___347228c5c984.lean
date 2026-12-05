-- Prove2me | solution 1 for P2M_GlobalTheory_SstPer_Cob_coef___347228c5c984
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:59:35.146273+00:00
-- url     : https://prove2.me/submissions/6265efe9-eee8-4d71-89b4-cf450ee30632

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_71.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EcoefQNormLe
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_a1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemistableExpCocycleCoboundaryModFil
import Theorems.hex_0d.hex_f0.Thm_GlobalTheory_SstPer_Cob_aDp_zA_ecoef
import Theorems.hex_fd.hex_58.Thm_GlobalTheory_SstPer_Cob_padicInt_hom_ext_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.SstPer GlobalTheory.SstPer.Cob
variable {l : ℕ} [Fact l.Prime]
theorem solution (C : Core l) {K : FinExt l} (bk : BK K) {I : Ideal (Per.BdRp l)} (H : bk.S →+* Per.BdRp l ⧸ I)
    (hH : ∀ w, H (PowerSeries.C w) = Ideal.Quotient.mk I (aDp l (wA l bk.a w))) {KK L n : ℕ}
    (hn : ‖ecoefQ l KK L n‖ ≤ 1) :
    H (PowerSeries.C (algebraMap ℤ_[l] (Wq l bk.a) ((-1) ^ n * ecoef l KK L n))) =
      (l : Per.BdRp l ⧸ I) ^ KK * Ideal.Quotient.mk I (qD C ((n.factorial : ℚ)⁻¹)) *
        (-(Ideal.Quotient.mk I (qD C ((l : ℚ)⁻¹)) ^ L)) ^ n := by
  rw [hH, AlgHom.commutes, padicInt_hom_ext_pt (algebraMap ℤ_[l] (Ainf l)) (Per.zA l)]
  rw [map_mul, map_pow, map_neg, map_one, map_mul, map_pow, map_neg, map_one, aDp_zA_ecoef C hn]
  simp only [map_mul, map_pow, map_natCast, map_neg, map_one]
  ring
