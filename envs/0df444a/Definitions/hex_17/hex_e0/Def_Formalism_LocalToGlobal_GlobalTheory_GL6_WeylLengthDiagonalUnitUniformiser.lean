-- Prove2me | Definitions.hex_17.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_WeylLengthDiagonalUnitUniformiser
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL6_WeylLengthDiagonalUnitUniformiser
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T12:43:49.852582+00:00
-- url     : https://prove2.me/theorems/17e0fd0b-f3c3-589b-b249-8814715ffd68
-- title:
--   Weyl Length Diagonal Unit Uniformiser
-- statement:
--   Definitions and structural lemmas for Weyl Length Diagonal Unit Uniformiser, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/WeylLengthDiagonalUnitUniformiser.lean

import Definitions.hex_15.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_BwAValIntegralNonneg
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Mathlib
import Definitions.hex_d8.hex_3b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DoubleCosetDecompositionAll
import Definitions.hex_66.hex_41.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_InvariantKernelTraceVanishes
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_90.hex_c5.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwA_weyl_rowAct_closure
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open MvPolynomial
section Grade
variable (R : Type) [CommRing R] {r n : ℕ}
end Grade
section Support
variable (R : Type) [CommRing R] {r n : ℕ}
end Support
section Pieces
variable {r n : ℕ} (hn : n ≤ r) (ν : Fin n → ℕ)
def t2wPc (m : Fin r → ℕ) : Submodule ℤ (Formalism.GradedWeylDivisibility.weyl ℤ r n hn ν) :=
  (weightedHomogeneousSubmodule ℤ (Formalism.GradedWeylDivisibility.rowW r n) m).comap (Formalism.GradedWeylDivisibility.weyl ℤ r n hn ν).subtype
def t2wW (r D : ℕ) : Finset (Fin r → ℕ) := Fintype.piFinset fun _ => Finset.range (D + 1)
end Pieces
section Perm
variable (R : Type) [CommRing R] {r n : ℕ}
def t2wPm (σ : Equiv.Perm (Fin r)) : Matrix (Fin r) (Fin r) R := Matrix.of fun x b => if b = σ x then 1 else 0
def t2wE (σ : Equiv.Perm (Fin r)) : Fin r × Fin n → Fin r × Fin n := fun v => (σ v.1, v.2)
theorem row_action_perm_eq_rename (σ : Equiv.Perm (Fin r)) :
    Formalism.GradedWeylDivisibility.rowAct R (n := n) (t2wPm R σ) = MvPolynomial.rename (t2wE σ) := by
  apply MvPolynomial.algHom_ext
  intro v
  simp only [Formalism.GradedWeylDivisibility.rowAct, MvPolynomial.aeval_X, MvPolynomial.rename_X, t2wPm, t2wE, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ v.1)]
  · simp
  · intro b _ hb
    simp [hb]
  · simp
theorem swap_perm_eq_elementary_product (x y : Fin r) (hxy : x ≠ y) :
    t2wPm R (Equiv.swap x y) = (1 + Matrix.single y x 1) * (1 + Matrix.single x y (-1)) * (1 + Matrix.single y x 1) *
      (1 + Matrix.single y y (-2)) := by
  have hyx : y ≠ x := Ne.symm hxy
  simp only [add_mul, mul_add, mul_one, one_mul, Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne, ne_eq, hxy, hyx, not_false_eq_true, add_zero, zero_add]
  ext i j
  simp only [t2wPm, Matrix.of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
    Matrix.zero_apply, Equiv.swap_apply_def]
  by_cases hi : i = x <;> by_cases hj : j = x <;> by_cases hi' : i = y <;> by_cases hj' : j = y <;>
    simp_all [eq_comm] <;> ring_nf
theorem t2w_pm_mul_lemma (f g : Equiv.Perm (Fin r)) :
    t2wPm R (f * g) = t2wPm R g * t2wPm R f := by
  ext i j
  simp only [t2wPm, Matrix.of_apply, Matrix.mul_apply, Equiv.Perm.mul_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (g i)]
  · by_cases h : j = f (g i) <;> simp [h]
  · intro b _ hb
    simp [hb]
  · simp
theorem perm_matrix_mem_elementary_closure (σ : Equiv.Perm (Fin r)) :
    t2wPm R σ ∈ Submonoid.closure (bwA_elem R) := by
  refine Equiv.Perm.swap_induction_on σ ?_ ?_
  · have h1 : t2wPm R (1 : Equiv.Perm (Fin r)) = 1 := by
      ext i j
      simp [t2wPm, Matrix.one_apply, @eq_comm _ j i]
    rw [h1]
    exact Submonoid.one_mem _
  · intro f x y hxy hf
    rw [t2w_pm_mul_lemma, swap_perm_eq_elementary_product R x y hxy]
    refine Submonoid.mul_mem _ hf ?_
    refine Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ ?_ ?_) ?_) ?_ <;>
      exact Submonoid.subset_closure ⟨_, _, _, rfl⟩
theorem weyl_lattice_perm_stable (hn : n ≤ r) (ν : Fin n → ℕ) (σ : Equiv.Perm (Fin r)) (f : MvPolynomial (Fin r × Fin n) R)
    (hf : f ∈ Formalism.GradedWeylDivisibility.weyl R r n hn ν) : MvPolynomial.rename (t2wE σ) f ∈ Formalism.GradedWeylDivisibility.weyl R r n hn ν := by
  rw [← row_action_perm_eq_rename R σ]
  exact bwA_weyl_rowAct_closure (R := R) hn ν _ (perm_matrix_mem_elementary_closure R σ) f hf
theorem row_weight_rename_perm (σ : Equiv.Perm (Fin r)) (d : Fin r × Fin n →₀ ℕ) :
    Finsupp.weight (Formalism.GradedWeylDivisibility.rowW r n) (Finsupp.mapDomain (t2wE σ) d) =
      Finsupp.weight (Formalism.GradedWeylDivisibility.rowW r n) d ∘ σ.symm := by
  classical
  refine Finsupp.induction_linear d ?_ ?_ ?_
  · funext a
    simp
  · intro f g hf hg
    rw [Finsupp.mapDomain_add, map_add, map_add, hf, hg]
    rfl
  · intro v k
    funext a
    simp [Finsupp.mapDomain_single, Finsupp.weight_apply, Finsupp.sum_single_index, t2wE,
      Formalism.GradedWeylDivisibility.rowW, Pi.single_apply, Equiv.symm_apply_eq]
theorem weighted_homogeneous_rename_perm (σ : Equiv.Perm (Fin r)) (f : MvPolynomial (Fin r × Fin n) R) (m : Fin r → ℕ)
    (hf : IsWeightedHomogeneous (Formalism.GradedWeylDivisibility.rowW r n) f m) :
    IsWeightedHomogeneous (Formalism.GradedWeylDivisibility.rowW r n) (MvPolynomial.rename (t2wE σ) f) (m ∘ σ.symm) := by
  classical
  intro d hd
  have : ∃ u, Finsupp.mapDomain (t2wE σ) u = d ∧ MvPolynomial.coeff u f ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hd
    apply MvPolynomial.coeff_rename_eq_zero
    exact hcon
  obtain ⟨u, rfl, hu⟩ := this
  rw [row_weight_rename_perm, hf hu]
end Perm
section Sym
variable {r n : ℕ} (hn : n ≤ r) (ν : Fin n → ℕ)
def t2wRn (σ : Equiv.Perm (Fin r)) (m : Fin r → ℕ) : t2wPc hn ν m →ₗ[ℤ] t2wPc hn ν (m ∘ σ.symm) where
  toFun x := ⟨⟨MvPolynomial.rename (t2wE σ) (x : MvPolynomial (Fin r × Fin n) ℤ),
      weyl_lattice_perm_stable ℤ hn ν σ _ (x : Formalism.GradedWeylDivisibility.weyl ℤ r n hn ν).2⟩,
    (mem_weightedHomogeneousSubmodule _ _ _ _).2 (weighted_homogeneous_rename_perm ℤ σ _ m
      ((mem_weightedHomogeneousSubmodule _ _ _ _).1 x.2))⟩
  map_add' x y := by ext1; ext1; simp
  map_smul' c x := by ext1; ext1; simp
end Sym
section Basis
variable {r n : ℕ} (hn : n ≤ r) (ν : Fin n → ℕ)
end Basis
section abelian₂
open Formalism.BasicNotions
end abelian₂
section Diag
variable (R : Type) [CommRing R] {r n : ℕ}
end Diag
section LenBasis
end LenBasis
section Indep
variable {r n : ℕ} (hn : n ≤ r) (ν : Fin n → ℕ)
end Indep
section Factor
variable {r n : ℕ} (hn : n ≤ r) (ν : Fin n → ℕ)
end Factor
section FnOf
open Formalism.L2.Forms
variable {ι : Type} [Fintype ι] {n : ℕ}
def t2wDet : MvPolynomial (ι × Fin n × Fin n) ℂ :=
  ∏ τ : ι, (Matrix.of fun a b : Fin n => (MvPolynomial.X (τ, a, b) : MvPolynomial (ι × Fin n × Fin n) ℂ)).det
end FnOf
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases


