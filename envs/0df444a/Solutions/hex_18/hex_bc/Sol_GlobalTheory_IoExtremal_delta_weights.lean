-- Prove2me | solution 1 for GlobalTheory.IoExtremal.delta_weights
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:06:05.953101+00:00
-- url     : https://prove2.me/submissions/1755ea47-c3ac-45b1-b2b7-300eab931a0b

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_84.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PureTensorLIntertwine
import Definitions.hex_32.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMapMulInv
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_47.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCharFamIsVacVec
import Definitions.hex_5a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsFockVacAtOfIsThetaAt
import Definitions.hex_12.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCoordLatticeOfSelfDualFrameStatement
import Definitions.hex_ac.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalCompactActsOnRealVacuaByDetPowersStatement
import Definitions.hex_0c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExtremalUnitVectorSameHighestImageStatement
import Definitions.hex_22.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MinorProductTorusWeightBlockTranslatesStatement
import Definitions.hex_da.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowestKTypeSmoothVectorsIsKStableStatement
import Definitions.hex_57.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorsInjectiveNonzeroVacuumStatement
import Definitions.hex_22.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorMaximalCompactBasisSubstitutStatement
import Definitions.hex_4d.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchrodingerIntertwinerInjectiveSchwartzBruhatStatement
import Definitions.hex_5f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonvanishingFiniteDatumDefiniteLiftStatement
import Definitions.hex_3c.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PureTensorOSmul
import Theorems.hex_e7.hex_65.Thm_GlobalTheory_IoExtremal_eq_of_exp_eq
import Theorems.hex_2e.hex_0a.Thm_GlobalTheory_IoExtremal_sub_diag
import Theorems.hex_4f.hex_3c.Thm_GlobalTheory_IoExtremal_tw_block
import Theorems.hex_da.hex_f2.Thm_GlobalTheory_IoExtremal_tw_diag
import Theorems.hex_16.hex_1a.Thm_GlobalTheory_T_minorProduct_torusWeight_block_translates
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.IoExtremal
variable {D : D7}
theorem coeff_scale {ι : Type} (t : ι → ℂ) (s : ι →₀ ℕ) (y : MvPolynomial ι ℂ) :
    MvPolynomial.coeff s (MvPolynomial.aeval (fun v => t v • (MvPolynomial.X v : MvPolynomial ι ℂ)) y) =
      (s.prod fun v k => t v ^ k) * MvPolynomial.coeff s y := by
  classical
  induction y using MvPolynomial.induction_on' with
  | monomial k c =>
    have : MvPolynomial.aeval (fun v => t v • (MvPolynomial.X v : MvPolynomial ι ℂ)) (MvPolynomial.monomial k c) =
        MvPolynomial.monomial k ((k.prod fun v k => t v ^ k) * c) := by
      rw [MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq]
      simp only [MvPolynomial.smul_eq_C_mul, mul_pow, Finsupp.prod_mul, map_mul, map_finsuppProd, map_pow,
        MvPolynomial.algebraMap_eq]
      ring
    rw [this, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs with h
    · rw [h]
    · rw [mul_zero]
  | add p q hp hq => rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, hp, hq, mul_add]
end GlobalTheory.IoExtremal
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IoExtremal
variable {D : D7}
open Classical
theorem solution {m n : ℕ} (p q : D.what₂.Tau → ℕ) (ap am : D.what₂.Tau → ℕ → ℕ) (τ : D.what₂.Tau) {ε : Fin m → Bool}
    (hε : ∀ a, ε a = decide ((a : ℕ) < p τ)) (χ : Matrix (Fin m) (Fin m) ℂ → ℂ) (κ : Fin m → ℝ)
    (hχ : ∀ t : Fin m → ℝ, χ (diagonal fun a => Complex.exp ((t a : ℂ) * Complex.I)) =
      Complex.exp (((∑ a, κ a * t a : ℝ) : ℂ) * Complex.I))
    (π : Matrix (Fin m) (Fin m) ℂ → PolF D m n →ₗ[ℂ] PolF D m n)
    (hπ : ∀ k P, π k P = χ k • sub (Function.update (fun _ => 1) τ (tw ε k)) P) :
    ∃ μ : Fin m → ℝ, (∀ t : Fin m → ℝ, π (diagonal fun a => Complex.exp ((t a : ℂ) * Complex.I)) (delta p q ap am) =
        Complex.exp (((∑ a, μ a * t a : ℝ) : ℂ) * Complex.I) • delta p q ap am) ∧
      ∀ (ν : Fin m → ℝ) (y : PolF D m n),
        y ∈ Submodule.span ℂ {z | ∃ k ∈ Formalism.REAL.Kset ε, z = π k (delta p q ap am)} → y ≠ 0 →
        (∀ t : Fin m → ℝ, π (diagonal fun a => Complex.exp ((t a : ℂ) * Complex.I)) y =
          Complex.exp (((∑ a, ν a * t a : ℝ) : ℂ) * Complex.I) • y) →
        ∑ a : Fin m, ν a * (if ε a then -((a : ℕ) : ℝ) else ((a : ℕ) : ℝ)) ≤
          ∑ a : Fin m, μ a * (if ε a then -((a : ℕ) : ℝ) else ((a : ℕ) : ℝ)) := by
  obtain ⟨e, h1, h2⟩ := GlobalTheory.T.minorProduct_torusWeight_block_translates D m n p q ap am τ
  refine ⟨fun a => κ a + (if ε a then 1 else -1) * e a, fun t => ?_, fun ν y hy hy0 hw => ?_⟩
  · rw [hπ, tw_diag, h1 _ _ (fun ρ hρ => Function.update_of_ne hρ _ _) (Function.update_self _ _ _), hχ, smul_smul]
    congr 1
    simp only [← Complex.exp_nat_mul]
    rw [← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    push_cast
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  · obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.1 hy0
    have hb : ∑ a : Fin m, (a : ℕ) * e a ≤ ∑ a : Fin m, ∑ j : Fin n, (a : ℕ) * s (τ, a, j) := by
      by_contra hn
      refine hs ?_
      clear hs hw hy0
      induction hy using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨k, hk, rfl⟩ := hz
        rw [hπ, MvPolynomial.coeff_smul, MvPolynomial.notMem_support_iff.1 fun h => hn (h2 _
          (fun ρ hρ => Function.update_of_ne hρ _ _)
          (fun a b hb ha => by rw [Function.update_self]; exact tw_block hε hk a b hb ha) s h), smul_zero]
      | zero => rfl
      | add a b _ _ ha hb => rw [MvPolynomial.coeff_add, ha, hb, add_zero]
      | smul c a _ ha => rw [MvPolynomial.coeff_smul, ha, smul_zero]
    have key : ∑ a : Fin m, ν a * (if ε a then -((a : ℕ) : ℝ) else ((a : ℕ) : ℝ)) =
        ∑ a : Fin m, κ a * (if ε a then -((a : ℕ) : ℝ) else ((a : ℕ) : ℝ)) -
          ((∑ a : Fin m, ∑ j : Fin n, (a : ℕ) * s (τ, a, j) : ℕ) : ℝ) := by
      refine eq_of_exp_eq fun r => ?_
      have h := congrArg (MvPolynomial.coeff s) (hw fun a => r * (if ε a then -((a : ℕ) : ℝ) else ((a : ℕ) : ℝ)))
      rw [hπ, tw_diag, sub_diag, hχ, MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, coeff_scale, smul_eq_mul,
        smul_eq_mul, ← mul_assoc] at h
      have h' := mul_right_cancel₀ hs h
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_prod_type,
        Finset.prod_eq_single τ (fun ρ _ hρ => by simp [hρ]) (fun h => (h (Finset.mem_univ _)).elim),
        Fintype.prod_prod_type] at h'
      simp only [if_true, ← Complex.exp_nat_mul, ← Complex.exp_sum, ← Complex.exp_add] at h'
      refine Eq.trans ?_ (h'.symm.trans ?_)
      · simp only [Finset.mul_sum, mul_left_comm]
      · congr 1
        push_cast
        simp only [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun j _ => ?_
          cases ε a <;> simp <;> ring
    rw [key]
    have hb' : ((∑ a : Fin m, (a : ℕ) * e a : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 hb
    refine (sub_le_sub_left hb' _).trans_eq ?_
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    cases ε a <;> simp <;> ring
