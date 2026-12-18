-- Prove2me | solution 1 for ThermalShadow.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:07:53.090483+00:00
-- url     : https://prove2.me/submissions/aa726a24-144c-47f9-9609-f3f9cbe8eaba

import Mathlib
import Definitions.hex_24.hex_61.Def_ThermalShadow_PhaseQuery

open Matrix ThermalShadow
open scoped ComplexOrder

namespace L7

section vec

variable {ι : Type*} [Fintype ι]

noncomputable def vn (v : ι → ℂ) : ℝ := Real.sqrt (∑ i, ‖v i‖ ^ 2)

lemma vn_eq (v : ι → ℂ) : vn v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ := by
  rw [EuclideanSpace.norm_eq]
  rfl

lemma vn_nonneg (v : ι → ℂ) : 0 ≤ vn v := Real.sqrt_nonneg _

lemma vn_add_le (v w : ι → ℂ) : vn (v + w) ≤ vn v + vn w := by
  simp only [vn_eq, WithLp.toLp_add]
  exact norm_add_le _ _

lemma vn_sub_le (v w : ι → ℂ) : vn (v - w) ≤ vn v + vn w := by
  simp only [vn_eq, WithLp.toLp_sub]
  exact norm_sub_le _ _

lemma vn_smul (c : ℂ) (v : ι → ℂ) : vn (c • v) = ‖c‖ * vn v := by
  simp only [vn_eq, WithLp.toLp_smul, norm_smul]

lemma vn_sq (v : ι → ℂ) : vn v ^ 2 = ∑ i, ‖v i‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)

lemma vn_sq_eq_re (v : ι → ℂ) : vn v ^ 2 = (star v ⬝ᵥ v).re := by
  rw [vn_sq]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.conj_mul']
  norm_cast

lemma cs (u v : ι → ℂ) : ‖star u ⬝ᵥ v‖ ≤ vn u * vn v := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 u : EuclideanSpace ℂ ι)
    (WithLp.toLp 2 v : EuclideanSpace ℂ ι)
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  rw [vn_eq, vn_eq, dotProduct_comm]
  exact h

variable [DecidableEq ι]

lemma vn_unitary (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) (v : ι → ℂ) :
    vn (U *ᵥ v) = vn v := by
  have hU' : Uᴴ * U = 1 := by
    rw [Matrix.mem_unitaryGroup_iff'] at hU
    exact hU
  have h2 : star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU', Matrix.vecMul_one]
  have h3 : vn (U *ᵥ v) ^ 2 = vn v ^ 2 := by rw [vn_sq_eq_re, vn_sq_eq_re, h2]
  exact (pow_left_inj₀ (vn_nonneg _) (vn_nonneg _) two_ne_zero).mp h3

/-- trace of `D · |a⟩⟨b|` -/
lemma trace_mul_vmv (D : Matrix ι ι ℂ) (a b : ι → ℂ) :
    trace (D * vecMulVec a b) = b ⬝ᵥ (D *ᵥ a) := by
  simp only [trace, diag, mul_apply, vecMulVec_apply, dotProduct, mulVec]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma vn_sq_orth {κ : Type*} [Fintype κ] [DecidableEq κ] (w : κ → ι → ℂ)
    (hw : ∀ i j, star (w i) ⬝ᵥ w j = if i = j then 1 else 0) (c : κ → ℂ) :
    vn (∑ i, c i • w i) ^ 2 = ∑ i, ‖c i‖ ^ 2 := by
  rw [vn_sq_eq_re]
  have h : star (∑ i, c i • w i) ⬝ᵥ (∑ i, c i • w i) = ∑ i, (starRingEnd ℂ (c i)) * c i := by
    rw [star_sum, sum_dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    rw [dotProduct_sum]
    simp only [star_smul, smul_dotProduct, dotProduct_smul, hw, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true, RCLike.star_def]
    ring
  rw [h, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.conj_mul']
  norm_cast

/-- the trace norm is attained against a contraction -/
lemma tn_contraction (D : Matrix ι ι ℂ) :
    ∃ S : Matrix ι ι ℂ, (∀ x, vn (S *ᵥ x) ≤ vn x) ∧ traceNorm D = (trace (D * S)).re := by
  set hM := Matrix.isHermitian_conjTranspose_mul_self D with hhM
  set e := hM.eigenvalues with he
  have he0 : ∀ i, 0 ≤ e i := fun i => (Matrix.posSemidef_conjTranspose_mul_self D).eigenvalues_nonneg i
  set b := hM.eigenvectorBasis with hb
  set w : ι → ι → ℂ := fun i => ⇑(b i) with hw
  have hwe : ∀ i, (Dᴴ * D) *ᵥ w i = (e i : ℂ) • w i := by
    intro i
    have := hM.mulVec_eigenvectorBasis i
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)] at this
    exact this
  have hworth : ∀ i j, star (w i) ⬝ᵥ w j = if i = j then 1 else 0 := by
    intro i j
    have h := (orthonormal_iff_ite.mp b.orthonormal) i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
    exact h
  have hDD : ∀ i j, star (D *ᵥ w i) ⬝ᵥ (D *ᵥ w j) = (e j : ℂ) * (if i = j then 1 else 0) := by
    intro i j
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec,
      hwe j, dotProduct_smul, hworth, smul_eq_mul]
  set y : ι → ι → ℂ := fun i => if e i = 0 then 0 else ((Real.sqrt (e i))⁻¹ : ℂ) • (D *ᵥ w i) with hy
  set S : Matrix ι ι ℂ := ∑ i, vecMulVec (w i) (star (y i)) with hS
  refine ⟨S, ?_, ?_⟩
  · intro x
    -- `S x = Σ_i ⟨yᵢ, x⟩ wᵢ`
    have hSx : S *ᵥ x = ∑ i, (star (y i) ⬝ᵥ x) • w i := by
      rw [hS, Matrix.sum_mulVec]
      apply Finset.sum_congr rfl
      intro i _
      rw [vecMulVec_mulVec, op_smul_eq_smul]
    rw [hSx]
    have h1 := vn_sq_orth w hworth (fun i => star (y i) ⬝ᵥ x)
    -- Bessel for the normalized images `yᵢ`, `eᵢ ≠ 0`
    set P := {i // e i ≠ 0}
    set v : P → EuclideanSpace ℂ ι := fun i => WithLp.toLp 2 (y i.1) with hv
    have hyP : ∀ i : P, y i.1 = ((Real.sqrt (e i.1))⁻¹ : ℂ) • (D *ᵥ w i.1) := by
      intro i; simp [hy, i.2]
    have hvorth : Orthonormal ℂ v := by
      rw [orthonormal_iff_ite]
      intro i j
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      show star (y i.1) ⬝ᵥ y j.1 = _
      rw [hyP i, hyP j, star_smul, smul_dotProduct, dotProduct_smul, hDD]
      have hei : 0 < e i.1 := lt_of_le_of_ne (he0 i.1) (Ne.symm i.2)
      have hsq : Real.sqrt (e i.1) * Real.sqrt (e i.1) = e i.1 := Real.mul_self_sqrt (he0 i.1)
      by_cases hij : i = j
      · subst hij
        simp only [if_true, mul_one, smul_eq_mul]
        have hs0 : Real.sqrt (e i.1) ≠ 0 := (Real.sqrt_pos.mpr hei).ne'
        simp only [RCLike.star_def, map_inv₀, Complex.conj_ofReal]
        have hsc : ((Real.sqrt (e i.1) : ℂ))⁻¹ * (((Real.sqrt (e i.1) : ℂ))⁻¹ * (e i.1 : ℂ)) = 1 := by
          rw [← mul_assoc, ← mul_inv, ← Complex.ofReal_mul, hsq, ← Complex.ofReal_inv,
            ← Complex.ofReal_mul, inv_mul_cancel₀ hei.ne', Complex.ofReal_one]
        exact hsc
      · have hij' : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
        simp [hij', hij]
    have hbes := hvorth.sum_inner_products_le (s := Finset.univ) (x := (WithLp.toLp 2 x : EuclideanSpace ℂ ι))
    have hinner : ∀ i : P, inner ℂ (v i) (WithLp.toLp 2 x : EuclideanSpace ℂ ι) = star (y i.1) ⬝ᵥ x := by
      intro i
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simp only [hinner] at hbes
    have hsplit : ∑ i, ‖star (y i) ⬝ᵥ x‖ ^ 2 = ∑ i : P, ‖star (y i.1) ⬝ᵥ x‖ ^ 2 := by
      rw [← Finset.sum_subtype (Finset.univ.filter (fun i => e i ≠ 0)) (by simp)
        (fun i => ‖star (y i) ⬝ᵥ x‖ ^ 2)]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs with hi
      · rfl
      · push_neg at hi
        simp [hy, hi]
    have hbes' : ∑ i : P, ‖star (y i.1) ⬝ᵥ x‖ ^ 2 ≤ vn x ^ 2 := by rw [vn_eq]; exact hbes
    have h2 : vn (∑ i, (star (y i) ⬝ᵥ x) • w i) ^ 2 ≤ vn x ^ 2 := by
      rw [h1, hsplit]; exact hbes'
    exact (pow_le_pow_iff_left₀ (vn_nonneg _) (vn_nonneg _) two_ne_zero).mp h2
  · -- the trace
    have htr : trace (D * S) = ∑ i, ((Real.sqrt (e i) : ℝ) : ℂ) := by
      rw [hS, Matrix.mul_sum, trace_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [trace_mul_vmv]
      by_cases hi : e i = 0
      · simp [hy, hi]
      · have hyi : y i = ((Real.sqrt (e i))⁻¹ : ℂ) • (D *ᵥ w i) := by simp [hy, hi]
        rw [hyi, star_smul, smul_dotProduct, hDD]
        simp only [if_true, mul_one, smul_eq_mul, RCLike.star_def, map_inv₀, Complex.conj_ofReal]
        have hei : 0 < e i := lt_of_le_of_ne (he0 i) (Ne.symm hi)
        have hs0 : Real.sqrt (e i) ≠ 0 := (Real.sqrt_pos.mpr hei).ne'
        have hsq : Real.sqrt (e i) * Real.sqrt (e i) = e i := Real.mul_self_sqrt (he0 i)
        have hsc : ((Real.sqrt (e i) : ℂ))⁻¹ * (e i : ℂ) = (Real.sqrt (e i) : ℂ) := by
          have hee : (e i : ℂ) = (Real.sqrt (e i) : ℂ) * (Real.sqrt (e i) : ℂ) := by
            rw [← Complex.ofReal_mul, hsq]
          rw [hee, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hs0), one_mul]
        exact hsc
    rw [htr, Complex.re_sum]
    simp only [Complex.ofReal_re]
    rfl

lemma quad_diff (S : Matrix ι ι ℂ) (hS : ∀ x, vn (S *ᵥ x) ≤ vn x) (u v : ι → ℂ)
    (hu : vn u = 1) (hv : vn v = 1) :
    ((star u ⬝ᵥ (S *ᵥ u)) - (star v ⬝ᵥ (S *ᵥ v))).re ≤ 2 * vn (u - v) := by
  have hsplit : (star u ⬝ᵥ (S *ᵥ u)) - (star v ⬝ᵥ (S *ᵥ v)) =
      star (u - v) ⬝ᵥ (S *ᵥ u) + star v ⬝ᵥ (S *ᵥ (u - v)) := by
    rw [star_sub, sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub]
    ring
  rw [hsplit]
  calc (star (u - v) ⬝ᵥ (S *ᵥ u) + star v ⬝ᵥ (S *ᵥ (u - v))).re
      ≤ ‖star (u - v) ⬝ᵥ (S *ᵥ u) + star v ⬝ᵥ (S *ᵥ (u - v))‖ := Complex.re_le_norm _
    _ ≤ ‖star (u - v) ⬝ᵥ (S *ᵥ u)‖ + ‖star v ⬝ᵥ (S *ᵥ (u - v))‖ := norm_add_le _ _
    _ ≤ vn (u - v) * vn (S *ᵥ u) + vn v * vn (S *ᵥ (u - v)) := add_le_add (cs _ _) (cs _ _)
    _ ≤ vn (u - v) * 1 + 1 * vn (u - v) := by
        apply add_le_add
        · apply mul_le_mul_of_nonneg_left _ (vn_nonneg _)
          rw [← hu]; exact hS u
        · rw [hv]
          apply mul_le_mul_of_nonneg_left _ zero_le_one
          exact hS _
    _ = 2 * vn (u - v) := by ring

/-- rank-one decomposition of a density matrix -/
lemma density_decomp (ρ : Matrix ι ι ℂ) (hρ : IsDensity ρ) :
    ∃ (lam : ι → ℝ) (ψ : ι → ι → ℂ), (∀ k, 0 ≤ lam k) ∧ (∑ k, lam k = 1) ∧ (∀ k, vn (ψ k) = 1) ∧
      ρ = ∑ k, ((lam k : ℝ) : ℂ) • vecMulVec (ψ k) (star (ψ k)) := by
  have hH := hρ.1.1
  refine ⟨hH.eigenvalues, fun k => ⇑(hH.eigenvectorBasis k), fun k => hρ.1.eigenvalues_nonneg k,
    ?_, ?_, ?_⟩
  · have htr := hH.trace_eq_sum_eigenvalues
    rw [hρ.2] at htr
    have := congrArg Complex.re htr
    simp only [Complex.one_re, Complex.re_sum, Complex.ofReal_re] at this
    exact this.symm
  · intro k
    rw [vn_eq]
    exact (hH.eigenvectorBasis).orthonormal.1 k
  · conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
    ext a b
    rw [Matrix.mul_apply, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.mul_diagonal, Matrix.smul_apply, vecMulVec_apply, Matrix.star_apply]
    simp only [Function.comp_apply, IsHermitian.eigenvectorUnitary_apply, Pi.star_apply,
      RCLike.star_def, smul_eq_mul]
    simp only [RCLike.ofReal_eq_complex_ofReal]
    ring

end vec

section query

variable {B W : Type*} [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W]

lemma exp_unit (x : ℝ) : Complex.exp (Real.pi * Complex.I * (x : ℂ)) *
    star (Complex.exp (Real.pi * Complex.I * (x : ℂ))) = 1 := by
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have : Real.pi * Complex.I * (x : ℂ) = ((Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]
  norm_num

lemma ctrl_unitary (f : B → ℝ) : ctrlPhase (W := W) f ∈ Matrix.unitaryGroup (Bool × B × W) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  unfold ctrlPhase
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext x
  simp only [Pi.star_apply]
  split_ifs
  · exact exp_unit _
  · simp

lemma ctrl_diff (f f₀ : B → ℝ) (φ : Bool × B × W → ℂ) :
    (ctrlPhase (W := W) f - ctrlPhase (W := W) f₀) *ᵥ φ = fun x =>
      (if x.1 then Complex.exp (Real.pi * Complex.I * (f x.2.1 : ℂ)) -
        Complex.exp (Real.pi * Complex.I * (f₀ x.2.1 : ℂ)) else 0) * φ x := by
  funext x
  unfold ctrlPhase
  rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]
  split_ifs <;> ring

/-- products of a list of matrices -/
noncomputable def Pg (g : ℕ → Matrix (Bool × B × W) (Bool × B × W) ℂ) (t : ℕ) :
    Matrix (Bool × B × W) (Bool × B × W) ℂ :=
  ((List.range t).map g).reverse.prod

lemma Pg_zero (g : ℕ → Matrix (Bool × B × W) (Bool × B × W) ℂ) : Pg g 0 = 1 := by
  simp [Pg]

lemma Pg_succ (g : ℕ → Matrix (Bool × B × W) (Bool × B × W) ℂ) (t : ℕ) :
    Pg g (t + 1) = g t * Pg g t := by
  simp [Pg, List.range_succ, List.reverse_append]

lemma Pg_unitary (g : ℕ → Matrix (Bool × B × W) (Bool × B × W) ℂ)
    (hg : ∀ s, g s ∈ Matrix.unitaryGroup (Bool × B × W) ℂ) (t : ℕ) :
    Pg g t ∈ Matrix.unitaryGroup (Bool × B × W) ℂ := by
  induction t with
  | zero => rw [Pg_zero]; exact Submonoid.one_mem _
  | succ t ih => rw [Pg_succ]; exact Submonoid.mul_mem _ (hg t) ih

lemma hybrid (g h : ℕ → Matrix (Bool × B × W) (Bool × B × W) ℂ)
    (hg : ∀ s, g s ∈ Matrix.unitaryGroup (Bool × B × W) ℂ) (x : Bool × B × W → ℂ) (t : ℕ) :
    vn (Pg g t *ᵥ x - Pg h t *ᵥ x) ≤
      ∑ s ∈ Finset.range t, vn ((g s - h s) *ᵥ (Pg h s *ᵥ x)) := by
  induction t with
  | zero => simp [Pg_zero, vn]
  | succ t ih =>
    rw [Finset.sum_range_succ, Pg_succ, Pg_succ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hsplit : g t *ᵥ (Pg g t *ᵥ x) - h t *ᵥ (Pg h t *ᵥ x) =
        g t *ᵥ (Pg g t *ᵥ x - Pg h t *ᵥ x) + (g t - h t) *ᵥ (Pg h t *ᵥ x) := by
      rw [Matrix.mulVec_sub, Matrix.sub_mulVec]
      abel
    rw [hsplit]
    refine le_trans (vn_add_le _ _) ?_
    rw [vn_unitary _ (hg t)]
    linarith

/-- the unitaries indexed by `ℕ` -/
noncomputable def Uq {T : ℕ} (U : Fin (T + 1) → Matrix.unitaryGroup (Bool × B × W) ℂ) (j : ℕ) :
    Matrix (Bool × B × W) (Bool × B × W) ℂ :=
  if h : j < T + 1 then (U ⟨j, h⟩ : Matrix _ _ ℂ) else 1

lemma Uq_unitary {T : ℕ} (U : Fin (T + 1) → Matrix.unitaryGroup (Bool × B × W) ℂ) (j : ℕ) :
    Uq U j ∈ Matrix.unitaryGroup (Bool × B × W) ℂ := by
  unfold Uq
  split_ifs
  · exact (U _).2
  · exact Submonoid.one_mem _

lemma qU_eq {T : ℕ} (U : Fin (T + 1) → Matrix.unitaryGroup (Bool × B × W) ℂ) (f : B → ℝ) :
    queryUnitary (fun j => (U j : Matrix _ _ ℂ)) f =
      Pg (fun s => Uq U (s + 1) * ctrlPhase (W := W) f) T * Uq U 0 := by
  unfold queryUnitary Pg
  congr 1
  · congr 2
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
      have hi : i < T := by simpa using h1
      simp only [Uq, dif_pos (show i + 1 < T + 1 by omega)]
      rfl

lemma avg_step (μ : (B → Bool) → ℝ) (hμ0 : ∀ f, 0 ≤ μ f) (hμ1 : ∑ f, μ f = 1) (f₀ : B → ℝ)
    (φ : Bool × B × W → ℂ) :
    ∑ f, μ f * vn ((ctrlPhase (W := W) (boolPhase f) - ctrlPhase (W := W) f₀) *ᵥ φ) ≤
      (⨆ b, Real.sqrt (∑ f, μ f *
        ‖Complex.exp (Real.pi * Complex.I * (boolPhase f b : ℂ)) -
          Complex.exp (Real.pi * Complex.I * (f₀ b : ℂ))‖ ^ 2)) * vn φ := by
  set Mb : B → ℝ := fun b => ∑ f, μ f *
    ‖Complex.exp (Real.pi * Complex.I * (boolPhase f b : ℂ)) -
      Complex.exp (Real.pi * Complex.I * (f₀ b : ℂ))‖ ^ 2 with hMb
  set M := ⨆ b, Real.sqrt (Mb b) with hM
  have hMb0 : ∀ b, 0 ≤ Mb b := fun b => Finset.sum_nonneg fun f _ => mul_nonneg (hμ0 f) (by positivity)
  have hle : ∀ b, Real.sqrt (Mb b) ≤ M := fun b =>
    le_ciSup (f := fun b => Real.sqrt (Mb b)) (Set.finite_range _).bddAbove b
  have hM0 : 0 ≤ M := Real.iSup_nonneg fun b => Real.sqrt_nonneg _
  have hMbM : ∀ b, Mb b ≤ M ^ 2 := by
    intro b
    have h1 := hle b
    have h2 : Real.sqrt (Mb b) ^ 2 = Mb b := Real.sq_sqrt (hMb0 b)
    rw [← h2]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  set a : (B → Bool) → ℝ := fun f => vn ((ctrlPhase (W := W) (boolPhase f) - ctrlPhase (W := W) f₀) *ᵥ φ)
    with ha
  have ha0 : ∀ f, 0 ≤ a f := fun f => vn_nonneg _
  -- second moment
  have hsq : ∑ f, μ f * a f ^ 2 ≤ M ^ 2 * vn φ ^ 2 := by
    have h1 : ∀ f, a f ^ 2 = ∑ x : Bool × B × W,
        ‖(if x.1 then Complex.exp (Real.pi * Complex.I * (boolPhase f x.2.1 : ℂ)) -
          Complex.exp (Real.pi * Complex.I * (f₀ x.2.1 : ℂ)) else 0)‖ ^ 2 * ‖φ x‖ ^ 2 := by
      intro f
      simp only [ha]
      rw [ctrl_diff, vn_sq]
      apply Finset.sum_congr rfl
      intro x _
      rw [norm_mul, mul_pow]
    simp only [h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [vn_sq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    have h2 : ∑ f, μ f * (‖(if x.1 then Complex.exp (Real.pi * Complex.I * (boolPhase f x.2.1 : ℂ)) -
          Complex.exp (Real.pi * Complex.I * (f₀ x.2.1 : ℂ)) else 0)‖ ^ 2 * ‖φ x‖ ^ 2) ≤
        Mb x.2.1 * ‖φ x‖ ^ 2 := by
      rw [hMb, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro f _
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (hμ0 f)
      split_ifs
      · exact le_rfl
      · simp only [norm_zero]
        norm_num
    calc _ ≤ Mb x.2.1 * ‖φ x‖ ^ 2 := h2
      _ ≤ M ^ 2 * ‖φ x‖ ^ 2 := mul_le_mul_of_nonneg_right (hMbM _) (by positivity)
  -- Cauchy–Schwarz against the probability weights
  have hcs : (∑ f, μ f * a f) ^ 2 ≤ ∑ f, μ f * a f ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun f => Real.sqrt (μ f))
      (fun f => Real.sqrt (μ f) * a f)
    have e1 : ∀ f, Real.sqrt (μ f) * (Real.sqrt (μ f) * a f) = μ f * a f := by
      intro f; rw [← mul_assoc, Real.mul_self_sqrt (hμ0 f)]
    have e2 : ∀ f, Real.sqrt (μ f) ^ 2 = μ f := fun f => Real.sq_sqrt (hμ0 f)
    have e3 : ∀ f, (Real.sqrt (μ f) * a f) ^ 2 = μ f * a f ^ 2 := by
      intro f; rw [mul_pow, e2]
    simp only [e1, e2, e3, hμ1, one_mul] at h
    exact h
  have hlhs0 : 0 ≤ ∑ f, μ f * a f := Finset.sum_nonneg fun f _ => mul_nonneg (hμ0 f) (ha0 f)
  have hfin : (∑ f, μ f * a f) ^ 2 ≤ (M * vn φ) ^ 2 := by
    rw [mul_pow]; exact le_trans hcs hsq
  exact (pow_le_pow_iff_left₀ hlhs0 (mul_nonneg hM0 (vn_nonneg _)) two_ne_zero).mp hfin

lemma norm_exp_pi (x : ℝ) : ‖Complex.exp (Real.pi * Complex.I * (x : ℂ))‖ = 1 := by
  have : Real.pi * Complex.I * (x : ℂ) = ((Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma part2 {T : ℕ} (μ : (B → Bool) → ℝ) (hμ0 : ∀ f, 0 ≤ μ f) (f₀ : B → ℝ) :
    (T : ℝ) * ⨆ b, Real.sqrt (∑ f, μ f *
        ‖Complex.exp (Real.pi * Complex.I * (boolPhase f b : ℂ)) -
          Complex.exp (Real.pi * Complex.I * (f₀ b : ℂ))‖ ^ 2) ≤
      2 * T * ⨆ b, Real.sqrt (∑ f ∈ Finset.univ.filter (fun f => boolPhase f b ≠ f₀ b), μ f) := by
  rcases isEmpty_or_nonempty B with hB | hB
  · simp [Real.iSup_of_isEmpty]
  · have hpt : ∀ b, (∑ f, μ f *
        ‖Complex.exp (Real.pi * Complex.I * (boolPhase f b : ℂ)) -
          Complex.exp (Real.pi * Complex.I * (f₀ b : ℂ))‖ ^ 2) ≤
        4 * ∑ f ∈ Finset.univ.filter (fun f => boolPhase f b ≠ f₀ b), μ f := by
      intro b
      rw [Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro f _
      split_ifs with h
      · have hn : ‖Complex.exp (Real.pi * Complex.I * (boolPhase f b : ℂ)) -
            Complex.exp (Real.pi * Complex.I * (f₀ b : ℂ))‖ ≤ 2 := by
          refine le_trans (norm_sub_le _ _) ?_
          rw [norm_exp_pi, norm_exp_pi]; norm_num
        have hn2 : ‖Complex.exp (Real.pi * Complex.I * (boolPhase f b : ℂ)) -
            Complex.exp (Real.pi * Complex.I * (f₀ b : ℂ))‖ ^ 2 ≤ 4 := by
          have := pow_le_pow_left₀ (norm_nonneg _) hn 2
          norm_num at this ⊢
          linarith
        nlinarith [hμ0 f]
      · push_neg at h
        rw [h, sub_self, norm_zero]
        simp
    have hsup : (⨆ b, Real.sqrt (∑ f, μ f *
        ‖Complex.exp (Real.pi * Complex.I * (boolPhase f b : ℂ)) -
          Complex.exp (Real.pi * Complex.I * (f₀ b : ℂ))‖ ^ 2)) ≤
        2 * ⨆ b, Real.sqrt (∑ f ∈ Finset.univ.filter (fun f => boolPhase f b ≠ f₀ b), μ f) := by
      apply ciSup_le
      intro b
      calc Real.sqrt (∑ f, μ f *
            ‖Complex.exp (Real.pi * Complex.I * (boolPhase f b : ℂ)) -
              Complex.exp (Real.pi * Complex.I * (f₀ b : ℂ))‖ ^ 2)
          ≤ Real.sqrt (4 * ∑ f ∈ Finset.univ.filter (fun f => boolPhase f b ≠ f₀ b), μ f) :=
            Real.sqrt_le_sqrt (hpt b)
        _ = 2 * Real.sqrt (∑ f ∈ Finset.univ.filter (fun f => boolPhase f b ≠ f₀ b), μ f) := by
            rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        _ ≤ 2 * ⨆ b, Real.sqrt (∑ f ∈ Finset.univ.filter (fun f => boolPhase f b ≠ f₀ b), μ f) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact le_ciSup (f := fun b => Real.sqrt
              (∑ f ∈ Finset.univ.filter (fun f => boolPhase f b ≠ f₀ b), μ f))
              (Set.finite_range _).bddAbove b
    calc (T : ℝ) * _ ≤ (T : ℝ) * (2 * ⨆ b, Real.sqrt
          (∑ f ∈ Finset.univ.filter (fun f => boolPhase f b ≠ f₀ b), μ f)) :=
          mul_le_mul_of_nonneg_left hsup (Nat.cast_nonneg T)
      _ = _ := by ring

end query

end L7


open L7 in
theorem solution {B W : Type*} [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W] {T : ℕ}
    (U : Fin (T + 1) → Matrix.unitaryGroup (Bool × B × W) ℂ)
    (ρ₀ : Matrix (Bool × B × W) (Bool × B × W) ℂ) (hρ₀ : IsDensity ρ₀)
    (μ : (B → Bool) → ℝ) (hμ0 : ∀ f, 0 ≤ μ f) (hμ1 : ∑ f, μ f = 1) (f₀ : B → ℝ) :
    traceNorm (mixedQueryOutput (fun j => (U j : Matrix _ _ ℂ)) ρ₀ μ -
        queryOutput (fun j => (U j : Matrix _ _ ℂ)) ρ₀ f₀) / 2 ≤
      T * ⨆ b, Real.sqrt (∑ f, μ f *
        ‖Complex.exp (Real.pi * Complex.I * (boolPhase f b : ℂ)) -
          Complex.exp (Real.pi * Complex.I * (f₀ b : ℂ))‖ ^ 2) ∧
    (T : ℝ) * ⨆ b, Real.sqrt (∑ f, μ f *
        ‖Complex.exp (Real.pi * Complex.I * (boolPhase f b : ℂ)) -
          Complex.exp (Real.pi * Complex.I * (f₀ b : ℂ))‖ ^ 2) ≤
      2 * T * ⨆ b, Real.sqrt (∑ f ∈ Finset.univ.filter (fun f => boolPhase f b ≠ f₀ b), μ f) := by
  refine ⟨?_, part2 μ hμ0 f₀⟩
  set M := ⨆ b, Real.sqrt (∑ f, μ f *
        ‖Complex.exp (Real.pi * Complex.I * (boolPhase f b : ℂ)) -
          Complex.exp (Real.pi * Complex.I * (f₀ b : ℂ))‖ ^ 2) with hM
  have hM0 : 0 ≤ M := Real.iSup_nonneg fun b => Real.sqrt_nonneg _
  set U' : Fin (T + 1) → Matrix (Bool × B × W) (Bool × B × W) ℂ := fun j => (U j : Matrix _ _ ℂ)
    with hU'
  set g : (B → ℝ) → ℕ → Matrix (Bool × B × W) (Bool × B × W) ℂ :=
    fun f s => Uq U (s + 1) * ctrlPhase (W := W) f with hg
  have hgu : ∀ f s, g f s ∈ Matrix.unitaryGroup (Bool × B × W) ℂ :=
    fun f s => Submonoid.mul_mem _ (Uq_unitary U _) (ctrl_unitary f)
  have hVeq : ∀ f, queryUnitary U' f = Pg (g f) T * Uq U 0 := fun f => qU_eq U f
  have hVu : ∀ f, queryUnitary U' f ∈ Matrix.unitaryGroup (Bool × B × W) ℂ := by
    intro f; rw [hVeq]; exact Submonoid.mul_mem _ (Pg_unitary _ (hgu f) T) (Uq_unitary U 0)
  obtain ⟨S, hS, htn⟩ := tn_contraction (mixedQueryOutput U' ρ₀ μ - queryOutput U' ρ₀ f₀)
  obtain ⟨lam, ψ, hlam0, hlam1, hψ, hρ⟩ := density_decomp ρ₀ hρ₀
  -- the trace of one output against `S`
  have htr : ∀ f, trace (queryOutput U' ρ₀ f * S) = ∑ k, ((lam k : ℝ) : ℂ) *
      (star (queryUnitary U' f *ᵥ ψ k) ⬝ᵥ (S *ᵥ (queryUnitary U' f *ᵥ ψ k))) := by
    intro f
    unfold queryOutput
    rw [hρ, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mul, trace_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul, smul_eq_mul]
    congr 1
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec, trace_mul_comm,
      trace_mul_vmv]
  have hμC : ∑ f, ((μ f : ℝ) : ℂ) = 1 := by exact_mod_cast hμ1
  have hmix : trace ((mixedQueryOutput U' ρ₀ μ - queryOutput U' ρ₀ f₀) * S) =
      ∑ f, ((μ f : ℝ) : ℂ) * (trace (queryOutput U' ρ₀ (boolPhase f) * S) -
        trace (queryOutput U' ρ₀ f₀ * S)) := by
    unfold mixedQueryOutput
    rw [Matrix.sub_mul, trace_sub, Matrix.sum_mul, trace_sum]
    simp only [Matrix.smul_mul, trace_smul, smul_eq_mul, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hμC, one_mul]
  -- the per-oracle bound
  set φ : (Bool × B × W) → ℕ → (Bool × B × W → ℂ) := fun k s => Pg (g f₀) s *ᵥ (Uq U 0 *ᵥ ψ k)
    with hφ
  have hφn : ∀ k s, vn (φ k s) = 1 := by
    intro k s
    simp only [hφ]
    rw [vn_unitary _ (Pg_unitary _ (hgu f₀) s), vn_unitary _ (Uq_unitary U 0), hψ k]
  have hper : ∀ f : B → Bool, (trace (queryOutput U' ρ₀ (boolPhase f) * S) -
      trace (queryOutput U' ρ₀ f₀ * S)).re ≤
      2 * ∑ k, lam k * ∑ s ∈ Finset.range T,
        vn ((ctrlPhase (W := W) (boolPhase f) - ctrlPhase (W := W) f₀) *ᵥ φ k s) := by
    intro f
    rw [htr, htr, ← Finset.sum_sub_distrib, Complex.re_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    rw [← mul_sub, Complex.re_ofReal_mul]
    have hq := quad_diff S hS (queryUnitary U' (boolPhase f) *ᵥ ψ k) (queryUnitary U' f₀ *ᵥ ψ k)
      (by rw [vn_unitary _ (hVu _), hψ k]) (by rw [vn_unitary _ (hVu _), hψ k])
    have hh := hybrid (g (boolPhase f)) (g f₀) (hgu _) (Uq U 0 *ᵥ ψ k) T
    have hstep : ∀ s y, vn ((g (boolPhase f) s - g f₀ s) *ᵥ y) =
        vn ((ctrlPhase (W := W) (boolPhase f) - ctrlPhase (W := W) f₀) *ᵥ y) := by
      intro s y
      simp only [hg]
      rw [← Matrix.mul_sub, ← Matrix.mulVec_mulVec, vn_unitary _ (Uq_unitary U _)]
    simp only [hstep] at hh
    have hV1 : queryUnitary U' (boolPhase f) *ᵥ ψ k = Pg (g (boolPhase f)) T *ᵥ (Uq U 0 *ᵥ ψ k) := by
      rw [hVeq, Matrix.mulVec_mulVec]
    have hV0 : queryUnitary U' f₀ *ᵥ ψ k = Pg (g f₀) T *ᵥ (Uq U 0 *ᵥ ψ k) := by
      rw [hVeq, Matrix.mulVec_mulVec]
    rw [hV1, hV0] at hq
    have h2 : ((star (queryUnitary U' (boolPhase f) *ᵥ ψ k) ⬝ᵥ
        (S *ᵥ (queryUnitary U' (boolPhase f) *ᵥ ψ k))) -
        (star (queryUnitary U' f₀ *ᵥ ψ k) ⬝ᵥ (S *ᵥ (queryUnitary U' f₀ *ᵥ ψ k)))).re ≤
        2 * ∑ s ∈ Finset.range T,
          vn ((ctrlPhase (W := W) (boolPhase f) - ctrlPhase (W := W) f₀) *ᵥ φ k s) := by
      rw [hV1, hV0]
      exact le_trans hq (mul_le_mul_of_nonneg_left hh (by norm_num))
    have := mul_le_mul_of_nonneg_left h2 (hlam0 k)
    linarith
  -- combine
  have hfinal : traceNorm (mixedQueryOutput U' ρ₀ μ - queryOutput U' ρ₀ f₀) ≤ 2 * T * M := by
    rw [htn, hmix, Complex.re_sum]
    calc ∑ f, (((μ f : ℝ) : ℂ) * (trace (queryOutput U' ρ₀ (boolPhase f) * S) -
          trace (queryOutput U' ρ₀ f₀ * S))).re
        = ∑ f, μ f * (trace (queryOutput U' ρ₀ (boolPhase f) * S) -
            trace (queryOutput U' ρ₀ f₀ * S)).re := by
          apply Finset.sum_congr rfl; intro f _; rw [Complex.re_ofReal_mul]
      _ ≤ ∑ f, μ f * (2 * ∑ k, lam k * ∑ s ∈ Finset.range T,
            vn ((ctrlPhase (W := W) (boolPhase f) - ctrlPhase (W := W) f₀) *ᵥ φ k s)) :=
          Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (hper f) (hμ0 f)
      _ = 2 * ∑ k, lam k * ∑ s ∈ Finset.range T, ∑ f, μ f *
            vn ((ctrlPhase (W := W) (boolPhase f) - ctrlPhase (W := W) f₀) *ᵥ φ k s) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro k _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro s _
          apply Finset.sum_congr rfl; intro f _
          ring
      _ ≤ 2 * ∑ k, lam k * ∑ s ∈ Finset.range T, M * vn (φ k s) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Finset.sum_le_sum; intro k _
          apply mul_le_mul_of_nonneg_left _ (hlam0 k)
          apply Finset.sum_le_sum; intro s _
          exact avg_step μ hμ0 hμ1 f₀ (φ k s)
      _ = 2 * T * M := by
          simp only [hφn, mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          rw [← Finset.sum_mul, hlam1]
          ring
  linarith
