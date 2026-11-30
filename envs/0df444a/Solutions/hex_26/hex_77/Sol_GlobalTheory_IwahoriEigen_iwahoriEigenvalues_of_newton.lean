-- Prove2me | solution 1 for GlobalTheory.IwahoriEigen.iwahoriEigenvalues_of_newton
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T07:13:02.660391+00:00
-- url     : https://prove2.me/submissions/9465cb4f-5999-462a-a378-a9643b897e57

import Mathlib
import Definitions.hex_3b.hex_fd.Def_Formalism_JacquetSubsetSums_JacquetSubsetSum
import Definitions.hex_67.hex_6d.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_IwahoriSubgroup
import Definitions.hex_44.hex_3d.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_PremisesModel
import Definitions.hex_83.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IwahoriEigenvaluesOfNewton
import Theorems.hex_69.hex_9a.Thm_GlobalTheory_IwahoriEigen_exists_root_of_coeff
import Theorems.hex_b4.hex_ef.Thm_GlobalTheory_IwahoriEigen_lt_one_iff_le_exp
import Theorems.hex_45.hex_28.Thm_GlobalTheory_IwahoriEigen_pow_dvd_iff
import Theorems.hex_22.hex_17.Thm_GlobalTheory_IwahoriEigen_isAdicComplete_span
import Theorems.hex_6f.hex_23.Thm_GlobalTheory_IwahoriEigen_isUnit_iff
import Theorems.hex_20.hex_dd.Thm_GlobalTheory_IwahoriEigen_isUnit_diag
import Theorems.hex_8a.hex_ec.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IwahoriSubgroup_mem_iwahoriInt_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open GlobalTheory GlobalTheory.IwahoriEigen
open GlobalTheory.IndefiniteRowSideFullHecke.IwahoriSubgroup WithZero
namespace GlobalTheory.IwahoriEigen
theorem _root_.solution (hN : Formalism.PacketSums.IwahoriNewton) : IwahoriEigenvalues := by
  intro F _ _ _ ϖ hϖ r a ha g hg
  obtain ⟨_, ⟨i₁, hi₁, rfl⟩, _, ⟨i₂, hi₂, rfl⟩, hg⟩ := hg
  have hπ1 : Valued.v ϖ < 1 := (lt_one_iff_le_exp _).2 hϖ.le
  have hπ0 : ϖ ≠ 0 := by
    intro h
    rw [h, map_zero] at hϖ
    exact WithZero.exp_ne_zero hϖ.symm
  let π : Int F := ⟨ϖ, hπ1.le⟩
  have : IsLocalRing (Int F) :=
    inferInstanceAs (IsLocalRing (Valued.v : Valuation F ℤᵐ⁰).valuationSubring)
  have := isAdicComplete_span π hϖ
  have hm : π ∈ IsLocalRing.maximalIdeal (Int F) := fun h => hπ1.ne ((isUnit_iff π).1 h)
  obtain ⟨N, hNa⟩ : ∃ N : ℤ, ∀ i, N ≤ a i := by
    obtain ⟨N, hN⟩ := (Set.finite_range a).bddBelow
    exact ⟨N, fun i => hN ⟨i, rfl⟩⟩
  let b : Fin r → ℕ := fun i => (a i - N).toNat
  have hab : ∀ i, a i = N + b i := fun i => by
    have := hNa i
    simp only [b]
    omega
  have hb : StrictAnti b := fun i j h => by
    have := ha h
    rw [hab, hab] at this
    omega
  have hlow : ∀ k : GL (Fin r) (Int F), k ∈ iwahoriInt F r → ∀ i j, j < i →
      π ∣ (k : Matrix (Fin r) (Fin r) (Int F)) i j := fun k hk i j h => by
    rw [← pow_one π, pow_dvd_iff, pow_one]
    exact ((lt_one_iff_le_exp _).1 ((mem_iwahoriInt_iff F r k).1 hk i j h)).trans hϖ.ge
  set G : Matrix (Fin r) (Fin r) (Int F) :=
    (i₁ : Matrix (Fin r) (Fin r) (Int F)) * Matrix.diagonal (fun i => π ^ b i) * i₂ with hG
  have hroot := exists_root_of_coeff π hm hb G.charpoly
    (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]) (fun j hj => by
      have := hN (Int F) π hm r b hb i₁ i₂ (isUnit_diag _ hi₁) (isUnit_diag _ hi₂)
        (hlow _ hi₁) (hlow _ hi₂) (r - j) (Nat.sub_le _ _)
      rwa [Nat.sub_sub_self hj] at this)
  choose y hy hyr using hroot
  have hgG : g = ϖ ^ N • G.map (Int F).subtype := by
    have : diagPow ϖ a = ϖ ^ N • (Matrix.diagonal (fun i => π ^ b i)).map (Int F).subtype := by
      rw [Matrix.diagonal_map (map_zero _), ← Matrix.diagonal_smul, diagPow]
      congr 1
      funext i
      rw [hab, zpow_add₀ hπ0]
      simp [π]
    rw [hg, this, hG, Matrix.map_mul, Matrix.map_mul, Matrix.mul_smul, Matrix.smul_mul]
    rfl
  let x : Fin r → F := fun i => ϖ ^ N * ((π ^ b i * y i : Int F) : F)
  have hv : ∀ i, Valued.v (x i) = WithZero.exp (-(a i)) := fun i => by
    have h1 := (isUnit_iff _).1 (hy i)
    simp only [x, Subring.coe_mul, SubmonoidClass.coe_pow, map_mul, map_zpow₀, map_pow, π, hϖ, h1,
      mul_one]
    rw [← WithZero.exp_zsmul, ← WithZero.exp_nsmul, ← WithZero.exp_add, hab]
    congr 1
    simp
    ring
  have hinj : Function.Injective x := fun i j h => by
    have h1 := hv i
    rw [h, hv j, WithZero.exp_inj] at h1
    exact ha.injective (by omega)
  have hx : ∀ i, g.charpoly.IsRoot (x i) := fun i => by
    have h1 : ((G.map (Int F).subtype).charpoly).IsRoot ((π ^ b i * y i : Int F) : F) := by
      rw [Matrix.charpoly_map]
      exact (hyr i).map
    rw [IsRoot.def, Matrix.eval_charpoly] at h1 ⊢
    have : Matrix.scalar (Fin r) (x i) - g =
        ϖ ^ N • (Matrix.scalar (Fin r) ((π ^ b i * y i : Int F) : F) - G.map (Int F).subtype) := by
      rw [hgG, smul_sub]
      congr 1
      rw [Matrix.scalar_apply, Matrix.scalar_apply, ← Matrix.diagonal_smul]
      rfl
    rw [this, Matrix.det_smul, h1, mul_zero]
  have hprod : g.charpoly = ∏ i, (X - C (x i)) := by
    refine eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C _ _) g.charpoly_monic ?_ ?_
    · exact Finset.prod_dvd_of_coprime
        (fun i _ j _ h => pairwise_coprime_X_sub_C hinj h) fun i _ => dvd_iff_isRoot.2 (hx i)
    · rw [Matrix.charpoly_natDegree_eq_dim, natDegree_finsetProd_X_sub_C_eq_card]
      simp
  exact ⟨⟨x, hinj, hprod, hv⟩, by rw [hprod]; exact separable_prod_X_sub_C_iff.2 hinj⟩
end GlobalTheory.IwahoriEigen
