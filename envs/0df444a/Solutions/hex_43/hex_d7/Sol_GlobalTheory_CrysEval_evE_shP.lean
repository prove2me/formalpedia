-- Prove2me | solution 1 for GlobalTheory.CrysEval.evE_shP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:13:03.364335+00:00
-- url     : https://prove2.me/submissions/f66265df-fb55-4486-83e9-c41c9583d3bd

import Mathlib
import Definitions.hex_b4.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingHomExtDense
import Definitions.hex_36.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DividedTwoVariableSubringSubsetGeneratorSetStatement
import Definitions.hex_1d.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobMemPPSetCongrStatement
import Definitions.hex_04.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedWittPowerSeriesMemDividedPowerSeriesGeStatement
import Definitions.hex_a9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TaylorShiftFrobeniusMemDividedTwoVariableGeneratStatement
import Definitions.hex_d7.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FactorialMulCoeffMemDividedPowerSeriesSubringStatement
import Definitions.hex_0a.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdPolyEvaluationOfMemDividedTwoVariableSetStatement
import Definitions.hex_05.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPolynomialApproxDividedTwoVariableSetStatement
import Definitions.hex_ca.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineEvalRingHomFrobeniusTaylor
import Theorems.hex_9a.hex_b3.Thm_GlobalTheory_CrysEval_evE_of_eq
import Theorems.hex_8c.hex_a3.Thm_GlobalTheory_CrysEval_fP_C
import Theorems.hex_b4.hex_67.Thm_GlobalTheory_CrysEval_fP_X
import Theorems.hex_3e.hex_c3.Thm_GlobalTheory_CrysEval_sep_teich_acris
import Theorems.hex_84.hex_6b.Thm_GlobalTheory_CrysEval_frobenius_teich_mul
import Theorems.hex_45.hex_6c.Thm_GlobalTheory_CrysEval_shP_mem
import Theorems.hex_99.hex_a1.Thm_GlobalTheory_CrysEval_shP_frobS_C
import Theorems.hex_18.hex_3d.Thm_GlobalTheory_CrysEval_shP_frobS_X
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BKReal_PiSys_Kunr_le_field
import Theorems.hex_4e.hex_11.Thm_GlobalTheory_BKReal_PiSys_gal_teich
import Theorems.hex_20.hex_62.Thm_GlobalTheory_BKReal_gal_wA
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter GlobalTheory.CrysPrism
open scoped Formalism.Per
open GlobalTheory GlobalTheory.CrysEval
variable {l : ℕ} [hl : Fact l.Prime] {a e : ℕ} [NeZero a] [NeZero e] {O K : Type} [CommRing O] [Algebra ℤ_[l] O]
  [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] [NormedAlgebra ℚ_[l] K] (t : Wq l a →ₐ[ℤ_[l]] O)
variable (ϖ : PiSys l e) (g : ↥(GK (ϖ.field a)))
variable (sh : K⟦X⟧ →+* K⟦X⟧⟦X⟧)
  (hsh : ∀ (f : K⟦X⟧) (i : ℕ), (i.factorial : K⟦X⟧) * coeff i (sh f) = (PowerSeries.derivative K)^[i] f)
include hsh
namespace GlobalTheory.CrysEval
theorem _root_.solution (x : (Wq l a)⟦X⟧) (hx : shP a sh (inclS t K (frobS l a x)) ∈ PPd t K e) :
    evE t ϖ g ⟨_, hx⟩ = ainfToAcris l (WittVector.frobenius (Per.σA (g : GQ l) (ϖ.ev a x))) := by
  let φ : (Wq l a)⟦X⟧ →+* Per.Acris l := (evE t ϖ g).comp
    (((shP a sh).comp ((inclS t K).comp (frobS l a))).codRestrict _ (shP_mem t sh hsh))
  let ψ : (Wq l a)⟦X⟧ →+* Per.Acris l := (ainfToAcris l).toRingHom.comp
    (WittVector.frobenius.comp ((Per.σA (g : GQ l)).comp (ϖ.ev a)))
  have hψX : ψ X = (ainfToAcris l ((1 + ϖ.mu g) * ϖ.teich)) ^ l := by
    change ainfToAcris l (WittVector.frobenius (Per.σA (g : GQ l) (ϖ.ev a X))) = _
    rw [PiSys.ev_X, PiSys.gal_teich, frobenius_teich_mul, map_pow]
  have hπ : ainfToAcris l ϖ.teich ∣ ψ X := by
    rw [hψX, map_mul]
    exact (dvd_mul_left _ _).trans (dvd_pow_self _ hl.out.ne_zero)
  have hg : ∀ y ∈ Kunr l a, (g : GQ l) y = y := fun y hy =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 g.2 y (ϖ.Kunr_le_field a hy)
  have hφC : ∀ w, φ (C w) = ψ (C w) := fun w => by
    change evE t ϖ g ⟨shP a sh (inclS t K (frobS l a (C w))), shP_mem t sh hsh _⟩ =
      ainfToAcris l (WittVector.frobenius (Per.σA (g : GQ l) (ϖ.ev a (C w))))
    rw [evE_of_eq t ϖ g _ _ (shP_frobS_C t sh hsh w), fP_C, Polynomial.coe_C, PiSys.ev_C, PiSys.ev_C,
      gal_wA l a hg, wA_sigma]
  have hφX : φ X = ψ X := by
    change evE t ϖ g ⟨shP a sh (inclS t K (frobS l a X)), shP_mem t sh hsh _⟩ =
      ainfToAcris l (WittVector.frobenius (Per.σA (g : GQ l) (ϖ.ev a X)))
    rw [evE_of_eq t ϖ g _ _ (shP_frobS_X t sh hsh), map_pow, map_add, fP_C, fP_X, Polynomial.coe_X, PiSys.ev_X,
      PiSys.gal_teich, frobenius_teich_mul, map_pow, map_mul, map_mul, map_add, map_one]
    ring
  have h := ringHom_ext_of_sep ψ φ (fun w => (hφC w).symm) hφX.symm (fun y hy => sep_teich_acris ϖ y fun n =>
    (pow_dvd_pow_of_dvd hπ n).trans (hy n))
  exact (RingHom.congr_fun h x).symm
end GlobalTheory.CrysEval
