-- Prove2me | solution 1 for GlobalTheory.BKReal.PiSys.iA_frob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:42:07.533475+00:00
-- url     : https://prove2.me/submissions/e819dc6a-9800-4a1d-825f-42d6b1cc1748

import Mathlib
import Definitions.hex_dd.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesVecReduceModUMulVec
import Definitions.hex_fc.hex_43.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsUltrametricDistFinExt
import Definitions.hex_e6.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAdicCompleteOfPowLe
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_42.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneWittTensorLatticeSurjectiveFixed
import Definitions.hex_be.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsGenIsUnitSub
import Theorems.hex_b5.hex_d8.Thm_GlobalTheory_BKReal_frobOA_tmul
import Theorems.hex_37.hex_1e.Thm_GlobalTheory_BK_frob_mem_A
import Theorems.hex_11.hex_53.Thm_GlobalTheory_Cyc_IoMap_algHom_unique
import Theorems.hex_b9.hex_eb.Thm_GlobalTheory_ExpImage_Lifts_frob
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_49.hex_75.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_expand


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK
open scoped Formalism.Per
open GlobalTheory GlobalTheory.BKReal
variable {l : ℕ} [hl : Fact l.Prime]
variable {a : ℕ} [NeZero a] {O : Type} [CommRing O] [Algebra ℤ_[l] O] (t : Wq l a →ₐ[ℤ_[l]] O)
variable (K : Type) [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
open GlobalTheory.BKReal.PiSys
variable {e : ℕ} (ϖ : PiSys l e) (O)
variable [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
variable {O}
variable (O)
namespace GlobalTheory.BKReal.PiSys
theorem _root_.solution (f : A O K) : ϖ.iA O K ⟨frob _ l f, frob_mem_A l f.2⟩ = frobOA l O (ϖ.iA O K f) := by
  obtain ⟨f, rfl⟩ := (equivA O K).surjective f
  have h0 : (⟨frob _ l (equivA O K f), frob_mem_A l (equivA O K f).2⟩ : A O K) =
      equivA _ _ (PowerSeries.expand l hl.out.ne_zero f) :=
    Subtype.ext (PowerSeries.map_expand _ _ _ _).symm
  have h1 : frobOA l O (ϖ.teichR O) = ϖ.teichR O ^ l := by
    rw [teichR, frobOA_tmul, Algebra.TensorProduct.tmul_pow, one_pow, WittVector.frobenius_eq_map_frobenius,
      teich, WittVector.map_teichmuller, frobenius_def, map_pow]
  have h2 : ((ϖ.evO O).comp (PowerSeries.expand l hl.out.ne_zero)) X = ϖ.teichR O ^ l := by
    rw [AlgHom.comp_apply, expand_X, map_pow, evO_X]
  rw [h0, iA_equivA, iA_equivA]
  refine AlgHom.congr_fun (GlobalTheory.Cyc.IoMap.algHom_unique ((ϖ.evO O).comp (PowerSeries.expand l hl.out.ne_zero))
    ((frobOA l O).comp (ϖ.evO O)) ?_ fun y hy => ϖ.sep_teichR O y fun n => ?_) f
  · rw [h2, AlgHom.comp_apply, evO_X, h1]
  · exact (pow_dvd_pow_of_dvd (dvd_pow_self _ hl.out.ne_zero) n).trans (h2 ▸ hy n)
end GlobalTheory.BKReal.PiSys
