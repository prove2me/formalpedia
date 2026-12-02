-- Prove2me | Definitions.hex_b5.hex_85.Def_Quantum_QuantumEntropy_Common_FaithfulApproximation
-- name    : Quantum_QuantumEntropy_Common_FaithfulApproximation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T00:49:19.304153+00:00
-- url     : https://prove2.me/theorems/b585424b-ac0b-5dd1-b13c-61b476ebce68
-- title:
--   Faithful Approximation
-- statement:
--   Definitions and structural lemmas for Faithful Approximation, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/Common/FaithfulApproximation.lean

import Definitions.hex_00.hex_b7.Def_Quantum_QuantumEntropy_Common_SupportOrder
import Definitions.hex_38.hex_5a.Def_Quantum_QuantumEntropy_Common_PositiveDefinitePerturbation
import Definitions.hex_8f.hex_b1.Def_Quantum_QuantumMechanics_Channel_Basic
import Definitions.hex_10.hex_b8.Def_Quantum_QuantumEntropy_Common_TraceReCore
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
import Theorems.hex_46.hex_ac.Thm_QuantumChannel_isCompletelyPositive_iff_cstarMatrix_nonneg
import Theorems.hex_fc.hex_dc.Thm_QuantumChannel_isCompletelyPositive_sum_krausTerm
import Theorems.hex_b3.hex_c1.Thm_QuantumEntropy_trace_re_pos_of_ne_zero
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockOp_star
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero


set_option autoImplicit true
namespace SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u
@[deprecated (since := "2026-09-05")]
alias outer_product_apply := QuantumChannel.outer_product_apply
lemma depolarizing_kraus_sum
    {ℋ 𝒦 : Type u} [Qudit ℋ] [Qudit 𝒦]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (bp : OrthonormalBasis ι ℂ 𝒦) (bq : OrthonormalBasis κ ℂ ℋ)
    (γ : L ℋ) (c : ℝ) :
    (∑ p : ι × κ, (krausTerm ((c : ℂ) • outer_product (bq p.2) (bp p.1)) : T ℋ 𝒦) γ)
      = ((c : ℂ) ^ 2 * Tr γ) • (1 : L 𝒦) := by
  classical
  -- Per-term: `(c•|eᵢ⟩⟨fⱼ|) γ (c•|eᵢ⟩⟨fⱼ|)† = c² ⟪fⱼ, γ fⱼ⟫
  -- • |eᵢ⟩⟨eᵢ|`.
  have hterm : ∀ (i : ι) (j : κ),
      ((krausTerm ((c : ℂ) • outer_product (bq j) (bp i)) : T ℋ 𝒦) γ) =
        ((c : ℂ) ^ 2 * inner ℂ (bq j) (γ (bq j))) •
          outer_product (bp i) (bp i) := by
    intro i j
    have hadj : LinearMap.adjoint ((c : ℂ) • outer_product (bq j) (bp i))
        = (c : ℂ) • outer_product (bp i) (bq j) := by
      rw [map_smulₛₗ, Complex.conj_ofReal]
      congr 1
      rw [outer_product_eq_rankOne, outer_product_eq_rankOne]
      apply LinearMap.toContinuousLinearMap.injective
      rw [LinearMap.adjoint_toContinuousLinearMap]
      exact InnerProductSpace.adjoint_rankOne (𝕜 := ℂ) (bp i) (bq j)
    change ((c : ℂ) • outer_product (bq j) (bp i)) ∘ₗ γ ∘ₗ
      LinearMap.adjoint ((c : ℂ) • outer_product (bq j) (bp i)) = _
    rw [hadj]
    ext x
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul,
      QuantumChannel.outer_product_apply, smul_smul]
    congr 1
    ring
  -- Reassemble the double sum into `(c² · Tr γ) • 1_𝒦`.
  have hTr : (∑ j, inner ℂ (bq j) (γ (bq j))) = Tr γ :=
    (LinearMap.trace_eq_sum_inner (T := γ) bq).symm
  have hId : (∑ i, outer_product (bp i) (bp i)) = (1 : L 𝒦) := by
    ext x
    simpa [LinearMap.sum_apply, QuantumChannel.outer_product_apply] using bp.sum_repr' x
  simp_rw [hterm]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.sum_smul, ← Finset.mul_sum, hTr]
  rw [← Finset.smul_sum, hId]
noncomputable def depolLinMap (ℋ 𝒦 : Type u) [Qudit ℋ] [Qudit 𝒦] [Nontrivial 𝒦] :
    L ℋ →ₗ[ℂ] L 𝒦 where
  toFun γ := (Tr γ / (Module.finrank ℂ 𝒦 : ℂ)) • (1 : L 𝒦)
  map_add' x y := by
    change (Tr (x + y) / (Module.finrank ℂ 𝒦 : ℂ)) • (1 : L 𝒦) =
         (Tr x / (Module.finrank ℂ 𝒦 : ℂ)) • (1 : L 𝒦) +
         (Tr y / (Module.finrank ℂ 𝒦 : ℂ)) • (1 : L 𝒦)
    rw [map_add, add_div, add_smul]
  map_smul' c x := by
    change (Tr (c • x) / (Module.finrank ℂ 𝒦 : ℂ)) • (1 : L 𝒦) =
         (RingHom.id ℂ) c • ((Tr x / (Module.finrank ℂ 𝒦 : ℂ)) • (1 : L 𝒦))
    rw [map_smul, smul_eq_mul, RingHom.id_apply, mul_div_assoc, mul_smul]
lemma cp_depolLinMap (ℋ 𝒦 : Type u) [Qudit ℋ] [Qudit 𝒦] [Nontrivial 𝒦] :
    QuantumChannel.IsCompletelyPositive (depolLinMap ℋ 𝒦) := by
  classical
  set m := Module.finrank ℂ 𝒦 with hm
  set n := Module.finrank ℂ ℋ with hn
  set bp : OrthonormalBasis (Fin m) ℂ 𝒦 := stdOrthonormalBasis ℂ 𝒦 with hbp
  set bq : OrthonormalBasis (Fin n) ℂ ℋ := stdOrthonormalBasis ℂ ℋ with hbq
  set V : Fin m × Fin n → (ℋ →ₗ[ℂ] 𝒦) :=
    fun p => (((Real.sqrt (m : ℝ))⁻¹ : ℝ) : ℂ) • outer_product (bq p.2) (bp p.1) with hV
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hc2 : ((((Real.sqrt (m : ℝ))⁻¹ : ℝ)) : ℂ) ^ 2 = ((m : ℂ))⁻¹ := by
    rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt hm_nn, Complex.ofReal_inv,
        Complex.ofReal_natCast]
  have hmap : depolLinMap ℋ 𝒦 = ∑ p : Fin m × Fin n, krausTerm (V p) := by
    apply LinearMap.ext; intro γ
    rw [LinearMap.sum_apply]
    change (Tr γ / (m : ℂ)) • (1 : L 𝒦) =
        ∑ p : Fin m × Fin n, (krausTerm (V p) : T ℋ 𝒦) γ
    rw [depolarizing_kraus_sum bp bq γ ((Real.sqrt (m : ℝ))⁻¹), hc2]
    congr 1
    ring
  rw [hmap]
  exact isCompletelyPositive_sum_krausTerm V
noncomputable def depolarizingChannel
    (ℋ 𝒦 : Type u) [Qudit ℋ] [Qudit 𝒦] [Nontrivial 𝒦] :
    QuantumChannel.CPTP ℋ 𝒦 := by
  let Ψ : CompletelyPositiveMap (L ℋ) (L 𝒦) :=
    { depolLinMap ℋ 𝒦 with
      map_cstarMatrix_nonneg' := by
        intro k M hM
        exact (QuantumChannel.isCompletelyPositive_iff_cstarMatrix_nonneg _).mp
          (cp_depolLinMap ℋ 𝒦) k M hM }
  exact
    { Ψ with
      trace_map := by
        intro ρ
        change Tr ρ = Tr ((Tr ρ / (Module.finrank ℂ 𝒦 : ℂ)) • (1 : L 𝒦))
        rw [map_smul, smul_eq_mul, LinearMap.trace_one,
          div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')] }
noncomputable def faithfulApprox
    {ℋ 𝒦 : Type u} [Qudit ℋ] [Nontrivial ℋ] [Qudit 𝒦] [Nontrivial 𝒦]
    (Φ : QuantumChannel.CPTP ℋ 𝒦) (lam : ℝ)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    QuantumChannel.CPTP ℋ 𝒦 where
  toFun X := ((1 - lam : ℝ) : ℂ) • Φ.toFun X +
    ((lam : ℝ) : ℂ) • (depolarizingChannel ℋ 𝒦).toFun X
  map_add' X Y := by
    change ((1 - lam : ℝ) : ℂ) • Φ.toLinearMap (X + Y) +
        ((lam : ℝ) : ℂ) • (depolarizingChannel ℋ 𝒦).toLinearMap (X + Y) =
      (((1 - lam : ℝ) : ℂ) • Φ.toLinearMap X +
          ((lam : ℝ) : ℂ) • (depolarizingChannel ℋ 𝒦).toLinearMap X) +
        (((1 - lam : ℝ) : ℂ) • Φ.toLinearMap Y +
          ((lam : ℝ) : ℂ) • (depolarizingChannel ℋ 𝒦).toLinearMap Y)
    rw [Φ.toLinearMap.map_add, (depolarizingChannel ℋ 𝒦).toLinearMap.map_add]
    simp only [smul_add]
    abel
  map_smul' c X := by
    change ((1 - lam : ℝ) : ℂ) • Φ.toLinearMap (c • X) +
        ((lam : ℝ) : ℂ) • (depolarizingChannel ℋ 𝒦).toLinearMap (c • X) =
      c • (((1 - lam : ℝ) : ℂ) • Φ.toLinearMap X +
        ((lam : ℝ) : ℂ) • (depolarizingChannel ℋ 𝒦).toLinearMap X)
    rw [Φ.toLinearMap.map_smul, (depolarizingChannel ℋ 𝒦).toLinearMap.map_smul]
    simp only [smul_add, smul_smul]
    rw [mul_comm c (((1 - lam : ℝ) : ℂ)), mul_comm c (((lam : ℝ) : ℂ))]
  map_cstarMatrix_nonneg' k M hM := by
    have hΦM : 0 ≤ M.map Φ.toCompletelyPositiveMap :=
      Φ.toCompletelyPositiveMap.map_cstarMatrix_nonneg' k M hM
    have hDM : 0 ≤ M.map (depolarizingChannel ℋ 𝒦).toCompletelyPositiveMap :=
      (depolarizingChannel ℋ 𝒦).toCompletelyPositiveMap.map_cstarMatrix_nonneg' k M hM
    have heq : M.map (fun X =>
        ((1 - lam : ℝ) : ℂ) • Φ.toFun X +
          ((lam : ℝ) : ℂ) • (depolarizingChannel ℋ 𝒦).toFun X) =
        ((1 - lam : ℝ) : ℂ) • M.map Φ.toCompletelyPositiveMap +
          ((lam : ℝ) : ℂ) • M.map (depolarizingChannel ℋ 𝒦).toCompletelyPositiveMap := by
      ext i j
      rfl
    change 0 ≤ M.map (fun X =>
      ((1 - lam : ℝ) : ℂ) • Φ.toFun X +
        ((lam : ℝ) : ℂ) • (depolarizingChannel ℋ 𝒦).toFun X)
    rw [heq]
    exact add_nonneg
      (smul_nonneg (Complex.zero_le_real.mpr (sub_nonneg.mpr hlam1)) hΦM)
      (smul_nonneg (Complex.zero_le_real.mpr hlam0) hDM)
  trace_map X := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← Φ.trace_map X, ← (depolarizingChannel ℋ 𝒦).trace_map X]
    push_cast
    ring
@[deprecated (since := "2026-09-05")]
alias trace_re_pos_of_ne_zero := QuantumEntropy.trace_re_pos_of_ne_zero
end SandwichedRenyiRelativeEntropy


