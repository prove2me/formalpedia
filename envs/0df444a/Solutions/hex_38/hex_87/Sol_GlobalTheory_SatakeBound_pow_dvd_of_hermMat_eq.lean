-- Prove2me | solution 1 for GlobalTheory.SatakeBound.pow_dvd_of_hermMat_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-24T20:31:26.485632+00:00
-- url     : https://prove2.me/submissions/ea4c5255-31ad-43de-aa3f-a4426d1d1529

import Mathlib
import Definitions.hex_55.hex_9d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SatakeTrivialRangeBound
import Definitions.hex_1b.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasBoundedSumsOne
import Definitions.hex_c5.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwasawaBlockTriangular
import Definitions.hex_19.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelativeLatticeVolumeOfDetValuation
import Definitions.hex_ae.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfHasValueAtInfinite
import Definitions.hex_f4.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormLeCard
import Definitions.hex_8e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsBorelSphRevInv
import Definitions.hex_d7.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormLeOfCompleteHomogeneousLe
import Definitions.hex_f1.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermiteReductionUnipotent
import Definitions.hex_9e.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PowDvdOfHermMatEq
import Theorems.hex_e4.hex_69.Thm_GlobalTheory_SatakeBound_eq_zero_of_upper
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero



set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL ValuativeRel
open GlobalTheory GlobalTheory.SatakeBound
variable {R : Type} [CommRing R] {n : ℕ}
variable {p : R} {a a' : Fin n → ℕ}
variable [IsDomain R]
namespace GlobalTheory.SatakeBound
theorem _root_.solution (hp : p ≠ 0) {c : HermIdx p a} {c' : HermIdx p a'} {W : Matrix (Fin n) (Fin n) R}
    (h : hermMat p a c = hermMat p a' c' * W) (i : Fin n) : p ^ a' i ∣ p ^ a i := by
  have hW : ∀ l, i < l → W l i = 0 :=
    eq_zero_of_upper (fun _ _ => hermMat_gt c') (fun l => W l i) _ (fun _ _ h1 h2 => h2.trans h1) fun l hl e => by
      rw [← Matrix.mul_apply, ← h, hermMat_gt c hl, hermMat_diag] at e
      exact (mul_eq_zero.1 e).resolve_left (pow_ne_zero _ hp)
  refine ⟨W i i, ?_⟩
  rw [← hermMat_diag c, h, Matrix.mul_apply, Finset.sum_eq_single i (fun s _ hs => ?_) (by simp), hermMat_diag]
  rcases lt_or_gt_of_ne hs with h1 | h1
  · rw [hermMat_gt c' h1, zero_mul]
  · rw [hW s h1, mul_zero]
end GlobalTheory.SatakeBound
