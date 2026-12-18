-- Prove2me | solution 1 for CollectivityEntanglement.proposition_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:20:51.503234+00:00
-- url     : https://prove2.me/submissions/64cef00e-6638-447a-9b66-10be788bfb96

import Mathlib
import Definitions.hex_c5.hex_93.Def_CollectivityEntanglement_Deviation

set_option autoImplicit false

open scoped BigOperators Matrix

open CollectivityEntanglement
open Classical

namespace A4CL6

noncomputable def nsq {ι : Type*} [Fintype ι] (x : ι → ℂ) : ℝ := ∑ i, Complex.normSq (x i)

lemma nsq_nonneg {ι : Type*} [Fintype ι] (x : ι → ℂ) : 0 ≤ nsq x :=
  Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _)

lemma nsq_smul {ι : Type*} [Fintype ι] (c : ℂ) (x : ι → ℂ) :
    nsq (c • x) = Complex.normSq c * nsq x := by
  unfold nsq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul]


noncomputable def cip {ι : Type*} [Fintype ι] (x y : ι → ℂ) : ℂ := ∑ i, star (x i) * y i

lemma cip_self {ι : Type*} [Fintype ι] (x : ι → ℂ) : cip x x = (nsq x : ℂ) := by
  unfold cip nsq
  push_cast
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Complex.normSq_eq_conj_mul_self]
  rfl

lemma cip_mulVec {ι : Type*} [Fintype ι] (x : ι → ℂ) (M : Matrix ι ι ℂ) (y : ι → ℂ) :
    cip x (M *ᵥ y) = cip (Mᴴ *ᵥ x) y := by
  unfold cip
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul,
    star_star, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

lemma cip_smul_left {ι : Type*} [Fintype ι] (c : ℂ) (x y : ι → ℂ) :
    cip (c • x) y = star c * cip x y := by
  unfold cip
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, star_mul']
  ring

lemma cip_smul_right {ι : Type*} [Fintype ι] (c : ℂ) (x y : ι → ℂ) :
    cip x (c • y) = c * cip x y := by
  unfold cip
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma cip_sub_right {ι : Type*} [Fintype ι] (x y z : ι → ℂ) :
    cip x (y - z) = cip x y - cip x z := by
  unfold cip
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Pi.sub_apply]
  ring

lemma cip_swap {ι : Type*} [Fintype ι] (x y : ι → ℂ) : cip y x = star (cip x y) := by
  unfold cip
  rw [star_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [star_mul', star_star, mul_comm]

lemma norm_cip_le {ι : Type*} [Fintype ι] (x y : ι → ℂ) :
    ‖cip x y‖ ≤ Real.sqrt (nsq x) * Real.sqrt (nsq y) := by
  unfold cip
  have h1 : ‖∑ i, star (x i) * y i‖ ≤ ∑ i, ‖x i‖ * ‖y i‖ := by
    refine le_trans (norm_sum_le _ _) (le_of_eq (Finset.sum_congr rfl (fun i _ => ?_)))
    rw [norm_mul, norm_star]
  have h2 : ∑ i, ‖x i‖ * ‖y i‖ ≤ Real.sqrt (∑ i, ‖x i‖ ^ 2) * Real.sqrt (∑ i, ‖y i‖ ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have e1 : nsq x = ∑ i, ‖x i‖ ^ 2 := by
    unfold nsq; exact Finset.sum_congr rfl (fun i _ => Complex.normSq_eq_norm_sq _)
  have e2 : nsq y = ∑ i, ‖y i‖ ^ 2 := by
    unfold nsq; exact Finset.sum_congr rfl (fun i _ => Complex.normSq_eq_norm_sq _)
  rw [e1, e2]
  exact le_trans h1 h2


section Spec

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The unitary of eigenvectors. -/
noncomputable def Umat {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : Matrix ι ι ℂ :=
  (hA.eigenvectorUnitary : Matrix ι ι ℂ)

lemma U_mul_star {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : Umat hA * (Umat hA)ᴴ = 1 := by
  have := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  rw [Unitary.coe_star, Matrix.star_eq_conjTranspose] at this
  exact this

lemma star_mul_U {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : (Umat hA)ᴴ * Umat hA = 1 := by
  have := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  rw [Matrix.star_eq_conjTranspose] at this
  exact this

lemma spec_A {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    A = Umat hA * Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * (Umat hA)ᴴ := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  rfl

lemma quad_diag (U : Matrix ι ι ℂ) (d : ι → ℂ) (x : ι → ℂ) :
    cip x ((U * Matrix.diagonal d * Uᴴ) *ᵥ x) =
      ∑ i, d i * (Complex.normSq ((Uᴴ *ᵥ x) i) : ℂ) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, cip_mulVec]
  unfold cip
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.mulVec_diagonal, Complex.normSq_eq_conj_mul_self, Complex.star_def]
  ring

lemma nsq_unitary (U : Matrix ι ι ℂ) (hU : U * Uᴴ = 1) (x : ι → ℂ) : nsq (Uᴴ *ᵥ x) = nsq x := by
  have h : cip (Uᴴ *ᵥ x) (Uᴴ *ᵥ x) = cip x x := by
    rw [← cip_mulVec x U (Uᴴ *ᵥ x), Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  rw [cip_self, cip_self] at h
  exact_mod_cast h

lemma diag_herm (U : Matrix ι ι ℂ) (d : ι → ℝ) :
    (U * Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * Uᴴ)ᴴ =
      U * Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * Uᴴ := by
  have hD : (Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)))ᴴ =
      Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    simp
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD]
  simp only [Matrix.mul_assoc]

lemma diag_mul_diag (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) (d e : ι → ℂ) :
    (U * Matrix.diagonal d * Uᴴ) * (U * Matrix.diagonal e * Uᴴ) =
      U * Matrix.diagonal (fun i => d i * e i) * Uᴴ := by
  have : (U * Matrix.diagonal d * Uᴴ) * (U * Matrix.diagonal e * Uᴴ) =
      U * Matrix.diagonal d * (Uᴴ * U) * Matrix.diagonal e * Uᴴ := by
    simp only [Matrix.mul_assoc]
  rw [this, hU, Matrix.mul_one, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]

lemma quad_diag_re (U : Matrix ι ι ℂ) (d : ι → ℝ) (x : ι → ℂ) :
    (cip x ((U * Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * Uᴴ) *ᵥ x)).re =
      ∑ i, d i * Complex.normSq ((Uᴴ *ᵥ x) i) := by
  rw [quad_diag, Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Complex.ofReal_mul, Complex.ofReal_re]

end Spec


variable {κ τ : Type*} [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]

lemma cip_eq_inner (x y : κ → ℂ) : cip x y = CollectivityEntanglement.inner x y := rfl

lemma vnorm_sq_nsq (x : κ → ℂ) : vnorm x ^ 2 = nsq x := by
  unfold vnorm nsq
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _))]

lemma specAsc_eq {M : Matrix τ τ ℂ} (hM : M.IsHermitian) :
    specAsc M = (List.ofFn hM.eigenvalues₀).reverse := by
  unfold specAsc
  rw [← hM.sort_roots_charpoly_eq_eigenvalues₀]
  have hre : M.charpoly.roots.map Complex.re = M.charpoly.roots.map RCLike.re := by
    congr 1
  rw [hre]
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
  · exact Multiset.pairwise_sort _ _
  · rw [List.pairwise_reverse]
    exact Multiset.pairwise_sort _ _
  · rw [← Multiset.coe_eq_coe, Multiset.coe_reverse, Multiset.sort_eq, Multiset.sort_eq]

lemma E0_eq {M : Matrix τ τ ℂ} (hM : M.IsHermitian) (hN : 1 ≤ Fintype.card τ) :
    E0 M = hM.eigenvalues₀ ⟨Fintype.card τ - 1, by omega⟩ := by
  unfold E0
  rw [specAsc_eq hM, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_reverse,
    List.getElem_ofFn]
  congr 1
  ext
  simp

lemma E1_eq {M : Matrix τ τ ℂ} (hM : M.IsHermitian) (hN : 2 ≤ Fintype.card τ) :
    E1 M = hM.eigenvalues₀ ⟨Fintype.card τ - 2, by omega⟩ := by
  unfold E1
  rw [specAsc_eq hM, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_reverse,
    List.getElem_ofFn]
  congr 1
  ext
  simp
  omega

/-- Eigenvectors: the columns of the eigenvector unitary. -/
noncomputable def uvec {M : Matrix τ τ ℂ} (hM : M.IsHermitian) (i : τ) : τ → ℂ :=
  Umat hM *ᵥ Pi.single i 1

lemma Ustar_uvec {M : Matrix τ τ ℂ} (hM : M.IsHermitian) (i : τ) :
    (Umat hM)ᴴ *ᵥ uvec hM i = Pi.single i 1 := by
  unfold uvec
  rw [Matrix.mulVec_mulVec, star_mul_U, Matrix.one_mulVec]

lemma M_uvec {M : Matrix τ τ ℂ} (hM : M.IsHermitian) (i : τ) :
    M *ᵥ uvec hM i = ((hM.eigenvalues i : ℝ) : ℂ) • uvec hM i := by
  unfold uvec Umat
  rw [Matrix.IsHermitian.eigenvectorUnitary_mulVec, hM.mulVec_eigenvectorBasis]
  funext j
  simp [Complex.real_smul]

lemma rayleigh {M : Matrix τ τ ℂ} (hM : M.IsHermitian) (x : τ → ℂ) :
    (cip x (M *ᵥ x)).re = ∑ i, hM.eigenvalues i * Complex.normSq (((Umat hM)ᴴ *ᵥ x) i) := by
  have hs := spec_A hM
  conv_lhs => rw [hs]
  exact quad_diag_re _ _ _

lemma nsq_U {M : Matrix τ τ ℂ} (hM : M.IsHermitian) (x : τ → ℂ) :
    nsq x = ∑ i, Complex.normSq (((Umat hM)ᴴ *ᵥ x) i) := by
  rw [← nsq_unitary (Umat hM) (U_mul_star hM) x]
  rfl

lemma Ustar_apply {M : Matrix τ τ ℂ} (hM : M.IsHermitian) (x : τ → ℂ) (i : τ) :
    ((Umat hM)ᴴ *ᵥ x) i = cip (uvec hM i) x := by
  unfold uvec cip
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.single_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp

lemma cip_mulVec' {ι ι' : Type*} [Fintype ι] [Fintype ι'] (x : ι → ℂ) (M : Matrix ι ι' ℂ)
    (y : ι' → ℂ) : cip x (M *ᵥ y) = cip (Mᴴ *ᵥ x) y := by
  unfold cip
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Finset.mul_sum, star_sum,
    star_mul, star_star, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

lemma idx_facts {M : Matrix τ τ ℂ} (hM : M.IsHermitian) (hN : 2 ≤ Fintype.card τ) :
    ∃ i0 i1 : τ, i0 ≠ i1 ∧ hM.eigenvalues i0 = E0 M ∧ hM.eigenvalues i1 = E1 M ∧
      (∀ i, E0 M ≤ hM.eigenvalues i) ∧ (∀ i, i ≠ i0 → E1 M ≤ hM.eigenvalues i) := by
  set N := Fintype.card τ with hNdef
  set e := Fintype.equivOfCardEq (Fintype.card_fin N) with he
  have hev : ∀ i, hM.eigenvalues i = hM.eigenvalues₀ (e.symm i) := fun i => rfl
  refine ⟨e ⟨N - 1, by omega⟩, e ⟨N - 2, by omega⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have := e.injective h
    simp only [Fin.mk.injEq] at this
    omega
  · rw [hev, Equiv.symm_apply_apply, E0_eq hM (by omega)]
  · rw [hev, Equiv.symm_apply_apply, E1_eq hM hN]
  · intro i
    rw [E0_eq hM (by omega), hev]
    apply hM.eigenvalues₀_antitone
    show (e.symm i).val ≤ N - 1
    have := (e.symm i).isLt
    omega
  · intro i hi
    rw [E1_eq hM hN, hev]
    apply hM.eigenvalues₀_antitone
    show (e.symm i).val ≤ N - 2
    have h1 : e.symm i ≠ ⟨N - 1, by omega⟩ := by
      intro h; apply hi; rw [← h, Equiv.apply_symm_apply]
    have h2 := (e.symm i).isLt
    have h3 : (e.symm i).val ≠ N - 1 := fun h => h1 (Fin.ext h)
    omega

lemma cip_sub_left (x y z : κ → ℂ) : cip (x - y) z = cip x z - cip y z := by
  unfold cip
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Pi.sub_apply, star_sub]
  ring

lemma cip_add_left' (x y z : κ → ℂ) : cip (x + y) z = cip x z + cip y z := by
  unfold cip
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Pi.add_apply, star_add]
  ring

lemma cip_add_right' (x y z : κ → ℂ) : cip x (y + z) = cip x y + cip x z := by
  unfold cip
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Pi.add_apply]
  ring

lemma nsq_eq_re (x : κ → ℂ) : nsq x = (cip x x).re := by
  rw [cip_self]; simp

end A4CL6


namespace A4CL7

open A4CL6

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

lemma cip_proj (R : Matrix κ κ ℂ) (hR : IsOrthProj R) (v : κ → ℂ) :
    cip v (R *ᵥ v) = (nsq (R *ᵥ v) : ℂ) := by
  rw [← cip_self]
  have h1 : R *ᵥ v = R *ᵥ (R *ᵥ v) := by rw [Matrix.mulVec_mulVec, hR.2]
  conv_lhs => rw [h1]
  rw [cip_mulVec, hR.1.eq]

lemma proj_orth (N : ℕ) (R : ℕ → Matrix κ κ ℂ) (hRproj : ∀ x, x ≤ N → IsOrthProj (R x))
    (hRsum : ∑ x ∈ Finset.range (N + 1), R x = 1) (x y : ℕ) (hx : x ≤ N) (hy : y ≤ N)
    (hxy : x ≠ y) : R y * R x = 0 := by
  have hv : ∀ v : κ → ℂ, R y *ᵥ (R x *ᵥ v) = 0 := by
    intro v
    set w := R x *ᵥ v with hw
    have hRxw : R x *ᵥ w = w := by rw [hw, Matrix.mulVec_mulVec, (hRproj x hx).2]
    have hsum : nsq w = ∑ z ∈ Finset.range (N + 1), nsq (R z *ᵥ w) := by
      have h1 : cip w w = ∑ z ∈ Finset.range (N + 1), cip w (R z *ᵥ w) := by
        have hid : (∑ z ∈ Finset.range (N + 1), R z) *ᵥ w = w := by rw [hRsum, Matrix.one_mulVec]
        calc cip w w = cip w ((∑ z ∈ Finset.range (N + 1), R z) *ᵥ w) := by rw [hid]
          _ = _ := by
            rw [Matrix.sum_mulVec]
            unfold cip
            simp only [Finset.sum_apply, Finset.mul_sum]
            rw [Finset.sum_comm]
      have h2 := congrArg Complex.re h1
      rw [← nsq_eq_re, Complex.re_sum] at h2
      rw [h2]
      refine Finset.sum_congr rfl (fun z hz => ?_)
      rw [cip_proj _ (hRproj z (by simpa [Nat.lt_succ_iff] using Finset.mem_range.mp hz))]
      simp
    have hsplit := Finset.add_sum_erase (Finset.range (N + 1)) (fun z => nsq (R z *ᵥ w))
      (Finset.mem_range.mpr (by omega : x < N + 1))
    simp only [hRxw] at hsplit
    have hzero : ∑ z ∈ (Finset.range (N + 1)).erase x, nsq (R z *ᵥ w) = 0 := by linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => nsq_nonneg (R z *ᵥ w))).mp hzero y
      (Finset.mem_erase.mpr ⟨Ne.symm hxy, Finset.mem_range.mpr (by omega)⟩)
    funext i
    have hi : Complex.normSq ((R y *ᵥ w) i) = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg ((R y *ᵥ w) j))).mp
        hall i (Finset.mem_univ _)
      exact this
    exact Complex.normSq_eq_zero.mp hi
  ext i j
  have := congrFun (hv (Pi.single j 1)) i
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at this
  simpa using this

lemma vnorm_eq_sqrt (v : κ → ℂ) : vnorm v = Real.sqrt (nsq v) := rfl

lemma vnorm_eq_euclid' (v : κ → ℂ) : vnorm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ κ)‖ := by
  rw [EuclideanSpace.norm_eq]
  unfold vnorm
  congr 1
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Complex.normSq_eq_norm_sq]

lemma vnorm_mulVec_le' (M : Matrix κ κ ℂ) (v : κ → ℂ) :
    vnorm (M *ᵥ v) ≤ CollectivityEntanglement.opNorm M * vnorm v := by
  rw [vnorm_eq_euclid', vnorm_eq_euclid']
  unfold CollectivityEntanglement.opNorm
  have h := (Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) M).le_opNorm (WithLp.toLp 2 v)
  rwa [Matrix.toEuclideanCLM_toLp] at h

lemma vnorm_add_le' (u v : κ → ℂ) : vnorm (u + v) ≤ vnorm u + vnorm v := by
  rw [vnorm_eq_euclid', vnorm_eq_euclid', vnorm_eq_euclid']
  exact norm_add_le _ _

lemma norm_cip_le' (x y : κ → ℂ) : ‖cip x y‖ ≤ vnorm x * vnorm y := by
  have h := norm_cip_le x y
  simpa [vnorm_eq_sqrt] using h

section Shells

variable (N : ℕ) (R : ℕ → Matrix κ κ ℂ)

/-- Sum of the shell projections over a finite set of indices. -/
noncomputable def Qs (S : Finset ℕ) : Matrix κ κ ℂ := ∑ y ∈ S, R y

variable {N R}

lemma Qs_herm (hR : ∀ x, IsOrthProj (R x)) (S : Finset ℕ) : (Qs R S)ᴴ = Qs R S := by
  unfold Qs
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl (fun x _ => (hR x).1.eq)

lemma Qs_mul_R (hR : ∀ x, IsOrthProj (R x)) (horth : ∀ x y, x ≠ y → R y * R x = 0)
    (S : Finset ℕ) (x : ℕ) : Qs R S * R x = if x ∈ S then R x else 0 := by
  unfold Qs
  rw [Finset.sum_mul]
  split_ifs with hx
  · rw [Finset.sum_eq_single x]
    · exact (hR x).2
    · intro y _ hy; exact horth x y (Ne.symm hy)
    · intro h; exact absurd hx h
  · apply Finset.sum_eq_zero
    intro y hy
    exact horth x y (fun h => hx (h ▸ hy))

lemma Qs_idem (hR : ∀ x, IsOrthProj (R x)) (horth : ∀ x y, x ≠ y → R y * R x = 0)
    (S : Finset ℕ) : Qs R S * Qs R S = Qs R S := by
  conv_lhs => rw [show Qs R S * Qs R S = ∑ x ∈ S, Qs R S * R x by unfold Qs; rw [Finset.mul_sum]]
  rw [Finset.sum_congr rfl (fun x hx => by rw [Qs_mul_R hR horth, if_pos hx])]
  rfl

lemma Qs_proj (hR : ∀ x, IsOrthProj (R x)) (horth : ∀ x y, x ≠ y → R y * R x = 0)
    (S : Finset ℕ) : IsOrthProj (Qs R S) :=
  ⟨Qs_herm hR S, Qs_idem hR horth S⟩

lemma Qs_disj (hR : ∀ x, IsOrthProj (R x)) (horth : ∀ x y, x ≠ y → R y * R x = 0)
    (S T : Finset ℕ) (hST : Disjoint S T) : Qs R S * Qs R T = 0 := by
  have h : Qs R S * Qs R T = ∑ x ∈ T, Qs R S * R x := by
    show Qs R S * (∑ x ∈ T, R x) = _
    rw [Finset.mul_sum]
  rw [h]
  apply Finset.sum_eq_zero
  intro x hx
  rw [Qs_mul_R hR horth, if_neg (Finset.disjoint_right.mp hST hx)]

lemma nsq_Qs (hR : ∀ x, IsOrthProj (R x)) (horth : ∀ x y, x ≠ y → R y * R x = 0)
    (S : Finset ℕ) (v : κ → ℂ) : nsq (Qs R S *ᵥ v) = ∑ y ∈ S, nsq (R y *ᵥ v) := by
  have h1 := cip_proj _ (Qs_proj hR horth S) v
  have h2 : cip v (Qs R S *ᵥ v) = ∑ y ∈ S, cip v (R y *ᵥ v) := by
    unfold Qs
    rw [Matrix.sum_mulVec]
    unfold cip
    simp only [Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [h2] at h1
  have h3 := congrArg Complex.re h1
  rw [Complex.re_sum, Complex.ofReal_re] at h3
  rw [← h3]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [cip_proj _ (hR y)]
  simp

end Shells

/-- Gap inequality in terms of the overlap with the ground state. -/
lemma hlow_gen (H : Matrix κ κ ℂ) (hH : H.IsHermitian) (Ω : κ → ℂ) (E Δ : ℝ)
    (hΩ : IsGappedGroundState H Ω E Δ) (φ : κ → ℂ) :
    Δ * (nsq φ - Complex.normSq (cip Ω φ)) ≤ (cip φ ((H - (E : ℂ) • 1) *ᵥ φ)).re := by
  obtain ⟨hΩn, hΩe, hgap⟩ := hΩ
  set M : Matrix κ κ ℂ := H - (E : ℂ) • 1 with hMdef
  have hMh : Mᴴ = M := by
    rw [hMdef, Matrix.conjTranspose_sub, hH.eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    simp
  have hMΩ : M *ᵥ Ω = 0 := by
    rw [hMdef, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hΩe, sub_self]
  have hnsqΩ : nsq Ω = 1 := by rw [← vnorm_sq_nsq, hΩn]; norm_num
  have hcipΩΩ : cip Ω Ω = 1 := by rw [cip_self, hnsqΩ]; simp
  set a := cip Ω φ with ha
  set ψ : κ → ℂ := φ - a • Ω with hψ
  have hψΩ : cip Ω ψ = 0 := by
    rw [hψ, cip_sub_right, cip_smul_right, hcipΩΩ, ← ha]; ring
  have hψΩ' : cip ψ Ω = 0 := by rw [cip_swap, hψΩ, star_zero]
  have hφ : φ = ψ + a • Ω := by rw [hψ]; abel
  have hnsq : nsq φ = nsq ψ + Complex.normSq a := by
    have h1 : cip φ φ = cip ψ ψ + (Complex.normSq a : ℂ) := by
      rw [hφ, cip_add_left', cip_add_right', cip_add_right', cip_smul_right, cip_smul_right,
        cip_smul_left, cip_smul_left, hψΩ, hψΩ', hcipΩΩ]
      rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]
      ring
    rw [nsq_eq_re, nsq_eq_re, h1, Complex.add_re, Complex.ofReal_re]
  have hMφ : M *ᵥ φ = M *ᵥ ψ := by
    rw [hφ, Matrix.mulVec_add, Matrix.mulVec_smul, hMΩ, smul_zero, add_zero]
  have hq : (cip φ (M *ᵥ φ)).re = (cip ψ (M *ᵥ ψ)).re := by
    rw [hMφ]
    have h0 : cip Ω (M *ᵥ ψ) = 0 := by rw [cip_mulVec, hMh, hMΩ]; simp [cip]
    rw [hφ, cip_add_left', cip_smul_left, h0, mul_zero, add_zero]
  rw [hq]
  have h := hgap ψ hψΩ
  rw [vnorm_sq_nsq] at h
  rw [hnsq]
  simp only [add_sub_cancel_right]
  exact h

lemma Ioc_eq_Ico' (z N : ℕ) : Finset.Ioc z N = Finset.Ico (z + 1) (N + 1) := by
  ext y; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega

lemma ceil_half (a : ℕ) : (⌈(a : ℝ) / 2⌉ : ℝ) = (((a + 1) / 2 : ℕ) : ℝ) := by
  obtain ⟨q, hq | hq⟩ := Nat.even_or_odd' a
  · subst hq
    have h1 : (2 * q + 1) / 2 = q := by omega
    rw [h1]
    have h2 : ((2 * q : ℕ) : ℝ) / 2 = ((q : ℤ) : ℝ) := by push_cast; ring
    rw [h2, Int.ceil_intCast]
    push_cast; rfl
  · subst hq
    have h1 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
    rw [h1]
    have : ⌈((2 * q + 1 : ℕ) : ℝ) / 2⌉ = (q : ℤ) + 1 := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    rw [this]
    push_cast
    ring

lemma theta_le (ρ : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1) :
    8 * ρ ^ 2 / (1 + 8 * ρ ^ 2) ≤ ρ ^ (1 / 2 : ℝ) := by
  set u := ρ ^ (1 / 2 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos h0 _
  have hu2 : u ^ 2 = ρ := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul h0.le]; norm_num
  have hu1 : u < 1 := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  rw [← hu2]
  nlinarith [sq_nonneg (u - 3 / 4), sq_nonneg (u ^ 2 - 3 / 4 * u), mul_pos hu0 hu0,
    sq_nonneg (2 * u ^ 2 - u - 1 / 2), sq_nonneg (u ^ 2 - u)]

end A4CL7


namespace A4CL3

open A4CL6 A4CL7

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {dims : ι → ℕ}

lemma vnorm_nonneg' {κ : Type*} [Fintype κ] (v : κ → ℂ) : 0 ≤ vnorm v := Real.sqrt_nonneg _

lemma prodOp_mul (A B : (i : ι) → Matrix (Fin (dims i)) (Fin (dims i)) ℂ) :
    prodOp A * prodOp B = prodOp (fun i => A i * B i) := by
  ext x w
  simp only [Matrix.mul_apply, prodOp]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.prod_mul_distrib]

lemma siteOp_eq (i : ι) (u : Matrix (Fin (dims i)) (Fin (dims i)) ℂ) :
    siteOp i u = prodOp (Function.update (fun j => (1 : Matrix (Fin (dims j)) (Fin (dims j)) ℂ)) i u) := by
  ext x y
  simp only [siteOp, prodOp]
  rw [Fintype.prod_eq_mul_prod_compl i, Function.update_self]
  have hupd : ∀ j, j ≠ i → Function.update (fun j => (1 : Matrix (Fin (dims j)) (Fin (dims j)) ℂ)) i u j = 1 :=
    fun j hj => Function.update_of_ne hj _ _
  have h1 : ∏ j ∈ {i}ᶜ, Function.update (fun j => (1 : Matrix (Fin (dims j)) (Fin (dims j)) ℂ)) i u j
      (x j) (y j) = ∏ j ∈ {i}ᶜ, (if x j = y j then (1 : ℂ) else 0) := by
    refine Finset.prod_congr rfl (fun j hj => ?_)
    rw [hupd j (by simpa using hj), Matrix.one_apply]
  have h : ∏ j ∈ {i}ᶜ, Function.update (fun j => (1 : Matrix (Fin (dims j)) (Fin (dims j)) ℂ)) i u j
      (x j) (y j) = if ∀ j, j ≠ i → x j = y j then 1 else 0 := by
    rw [h1, Finset.prod_boole]
    congr 1
    apply propext
    constructor
    · intro h j hj; exact h j (by simpa using hj)
    · intro h j hj; exact h j (by simpa using hj)
  rw [h]
  split_ifs <;> simp

lemma prodOp_eq_zero (A : (i : ι) → Matrix (Fin (dims i)) (Fin (dims i)) ℂ) (i : ι) (hi : A i = 0) :
    prodOp A = 0 := by
  ext x y
  simp only [prodOp, Matrix.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi]; rfl)

lemma prodOp_herm (A : (i : ι) → Matrix (Fin (dims i)) (Fin (dims i)) ℂ) (hA : ∀ i, (A i)ᴴ = A i) :
    (prodOp A)ᴴ = prodOp A := by
  ext x y
  simp only [Matrix.conjTranspose_apply, prodOp]
  rw [star_prod]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have := congrFun (congrFun (hA i) (x i)) (y i)
  rw [Matrix.conjTranspose_apply] at this
  exact this

section Local

variable {m : ℕ} (v : Fin m → ℂ)

lemma unit_sum (hv : vnorm v = 1) : ∑ a, star (v a) * v a = 1 := by
  have h2 : vnorm v ^ 2 = 1 := by rw [hv]; norm_num
  rw [vnorm_sq_nsq] at h2
  have h3 : ((nsq v : ℝ) : ℂ) = 1 := by rw [h2]; simp
  rw [← cip_self] at h3
  exact h3

lemma Ploc_idem (hv : vnorm v = 1) : Ploc v * Ploc v = Ploc v := by
  ext x y
  simp only [Ploc, CollectivityEntanglement.ketbra, Matrix.mul_apply]
  have h := unit_sum v hv
  calc ∑ a, v x * star (v a) * (v a * star (v y)) = v x * star (v y) * ∑ a, star (v a) * v a := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun a _ => ?_); ring
    _ = v x * star (v y) := by rw [h, mul_one]

lemma Ploc_herm : (Ploc v)ᴴ = Ploc v := by
  ext x y
  simp [Ploc, CollectivityEntanglement.ketbra, Matrix.conjTranspose_apply, mul_comm]

lemma Qloc_idem (hv : vnorm v = 1) : Qloc v * Qloc v = Qloc v := by
  unfold Qloc
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
    Ploc_idem v hv]
  abel

lemma Qloc_herm : (Qloc v)ᴴ = Qloc v := by
  unfold Qloc; rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Ploc_herm]

lemma Qloc_mul_Ploc (hv : vnorm v = 1) : Qloc v * Ploc v = 0 := by
  unfold Qloc; rw [Matrix.sub_mul, Matrix.one_mul, Ploc_idem v hv, sub_self]

lemma Ploc_mul_Qloc (hv : vnorm v = 1) : Ploc v * Qloc v = 0 := by
  unfold Qloc; rw [Matrix.mul_sub, Matrix.mul_one, Ploc_idem v hv, sub_self]

end Local

/-- The one-site factors of a sector projection. -/
noncomputable def secA (e : RefVecs dims) (X S : Finset ι) (i : ι) : Matrix (Fin (dims i)) (Fin (dims i)) ℂ :=
  if i ∈ S then Qloc (e i) else if i ∈ X then Ploc (e i) else 1

lemma sector_eq (e : RefVecs dims) (X S : Finset ι) : sectorProj e X S = prodOp (secA e X S) := rfl

lemma secA_herm (e : RefVecs dims) (X S : Finset ι) (i : ι) : (secA e X S i)ᴴ = secA e X S i := by
  unfold secA
  split_ifs
  · exact Qloc_herm _
  · exact Ploc_herm _
  · exact Matrix.conjTranspose_one

lemma sector_herm (e : RefVecs dims) (X S : Finset ι) : (sectorProj e X S)ᴴ = sectorProj e X S := by
  rw [sector_eq]; exact prodOp_herm _ (secA_herm e X S)

lemma sector_mul (e : RefVecs dims) (he : e.IsUnit) (X S T : Finset ι) (hS : S ⊆ X) (hT : T ⊆ X) :
    sectorProj e X S * sectorProj e X T = if S = T then sectorProj e X S else 0 := by
  rw [sector_eq, sector_eq, prodOp_mul]
  split_ifs with hST
  · subst hST
    congr 1
    funext i
    unfold secA
    split_ifs
    · exact Qloc_idem _ (he i)
    · exact Ploc_idem _ (he i)
    · exact Matrix.one_mul 1
  · have : ∃ i, (i ∈ S ∧ i ∉ T) ∨ (i ∉ S ∧ i ∈ T) := by
      by_contra h
      push Not at h
      apply hST
      ext i
      constructor
      · intro hi; exact (h i).1 hi
      · intro hi; by_contra hn; exact (h i).2 hn hi
    obtain ⟨i, hi⟩ := this
    apply prodOp_eq_zero _ i
    unfold secA
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [if_pos h1, if_neg h2, if_pos (hS h1)]; exact Qloc_mul_Ploc _ (he i)
    · rw [if_neg h1, if_pos (hT h2), if_pos h2]; exact Ploc_mul_Qloc _ (he i)

lemma Q_mul_sector (e : RefVecs dims) (he : e.IsUnit) (X S : Finset ι) (i : ι) (hi : i ∈ X) :
    Qproj e i * sectorProj e X S = if i ∈ S then sectorProj e X S else 0 := by
  unfold Qproj
  rw [siteOp_eq, sector_eq, prodOp_mul]
  split_ifs with hS
  · congr 1
    funext j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      unfold secA
      rw [if_pos hS]
      exact Qloc_idem _ (he j)
    · rw [Function.update_of_ne hj, Matrix.one_mul]
  · apply prodOp_eq_zero _ i
    rw [Function.update_self]
    unfold secA
    rw [if_neg hS, if_pos hi]
    exact Qloc_mul_Ploc _ (he i)

lemma sector_mul_Q (e : RefVecs dims) (he : e.IsUnit) (X S : Finset ι) (i : ι) (hi : i ∈ X) :
    sectorProj e X S * Qproj e i = if i ∈ S then sectorProj e X S else 0 := by
  unfold Qproj
  rw [siteOp_eq, sector_eq, prodOp_mul]
  split_ifs with hS
  · congr 1
    funext j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      unfold secA
      rw [if_pos hS]
      exact Qloc_idem _ (he j)
    · rw [Function.update_of_ne hj, Matrix.mul_one]
  · apply prodOp_eq_zero _ i
    rw [Function.update_self]
    unfold secA
    rw [if_neg hS, if_pos hi]
    exact Ploc_mul_Qloc _ (he i)

lemma Q_herm (e : RefVecs dims) (i : ι) : (Qproj e i)ᴴ = Qproj e i := by
  unfold Qproj
  rw [siteOp_eq]
  apply prodOp_herm
  intro j
  by_cases hj : j = i
  · subst hj; rw [Function.update_self]; exact Qloc_herm _
  · rw [Function.update_of_ne hj]; exact Matrix.conjTranspose_one

lemma Q_idem (e : RefVecs dims) (he : e.IsUnit) (i : ι) : Qproj e i * Qproj e i = Qproj e i := by
  unfold Qproj
  rw [siteOp_eq, prodOp_mul]
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj; rw [Function.update_self]; exact Qloc_idem _ (he j)
  · rw [Function.update_of_ne hj, Matrix.one_mul]

lemma P_herm (e : RefVecs dims) (i : ι) : (Pproj e i)ᴴ = Pproj e i := by
  unfold Pproj
  rw [siteOp_eq]
  apply prodOp_herm
  intro j
  by_cases hj : j = i
  · subst hj; rw [Function.update_self]; exact Ploc_herm _
  · rw [Function.update_of_ne hj]; exact Matrix.conjTranspose_one

lemma P_add_Q (e : RefVecs dims) (i : ι) : Pproj e i + Qproj e i = 1 := by
  unfold Pproj Qproj
  ext x y
  simp only [siteOp, Matrix.add_apply, Qloc]
  split_ifs with h
  · simp only [Matrix.sub_apply, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · have : x i ≠ y i := by
        intro hi; apply hxy; funext j; by_cases hj : j = i
        · subst hj; exact hi
        · exact h j hj
      simp [hxy, this]
  · have : x ≠ y := fun hxy => h (fun j _ => by rw [hxy])
    simp [Matrix.one_apply, this]

lemma piEq_herm (e : RefVecs dims) (X : Finset ι) (z : ℕ) : (piEq e X z)ᴴ = piEq e X z := by
  unfold piEq
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl (fun S _ => sector_herm e X S)

lemma piEq_idem (e : RefVecs dims) (he : e.IsUnit) (X : Finset ι) (z : ℕ) :
    piEq e X z * piEq e X z = piEq e X z := by
  unfold piEq
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  rw [Finset.mul_sum]
  have hSX : S ⊆ X := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  rw [Finset.sum_eq_single S]
  · rw [sector_mul e he X S S hSX hSX, if_pos rfl]
  · intro T hT hne
    have hTX : T ⊆ X := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    rw [sector_mul e he X S T hSX hTX, if_neg (Ne.symm hne)]
  · intro h; exact absurd hS h

lemma N_mul_piEq (e : RefVecs dims) (he : e.IsUnit) (X : Finset ι) (z : ℕ) :
    (∑ i ∈ X, Qproj e i) * piEq e X z = (z : ℂ) • piEq e X z := by
  unfold piEq
  rw [Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  have hSX : S ⊆ X := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  have hcard : S.card = z := (Finset.mem_filter.mp hS).2
  rw [Finset.sum_mul]
  rw [Finset.sum_congr rfl (fun i hi => Q_mul_sector e he X S i hi)]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
  rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSX, hcard]
  rw [← Nat.cast_smul_eq_nsmul ℂ]

lemma piEq_mul_N (e : RefVecs dims) (he : e.IsUnit) (X : Finset ι) (z : ℕ) :
    piEq e X z * (∑ i ∈ X, Qproj e i) = (z : ℂ) • piEq e X z := by
  unfold piEq
  rw [Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  have hSX : S ⊆ X := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  have hcard : S.card = z := (Finset.mem_filter.mp hS).2
  rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun i hi => sector_mul_Q e he X S i hi)]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
  rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSX, hcard]
  rw [← Nat.cast_smul_eq_nsmul ℂ]

end A4CL3


namespace A4P6

open A4CL6 A4CL7 A4CL3

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {dims : ι → ℕ}

lemma glue1_at (i : ι) (s : Fin (dims i)) (b : (j : {j : ι // j ≠ i}) → Fin (dims j)) :
    glue1 i s b i = s := by
  unfold glue1; simp

lemma glue1_ne (i : ι) (s : Fin (dims i)) (b : (j : {j : ι // j ≠ i}) → Fin (dims j)) (j : ι)
    (h : j ≠ i) : glue1 i s b j = b ⟨j, h⟩ := by
  unfold glue1; simp [h]

lemma glue1_eq (i : ι) (s : Fin (dims i)) (b : (j : {j : ι // j ≠ i}) → Fin (dims j)) :
    glue1 i s b = (Equiv.piSplitAt i (fun j => Fin (dims j))).symm (s, b) := by
  funext j
  by_cases h : j = i
  · subst h; rw [glue1_at]; simp [Equiv.piSplitAt]
  · rw [glue1_ne i s b j h]; simp [Equiv.piSplitAt, h]

lemma sum_cfg (i : ι) (F : Cfg dims → ℂ) :
    ∑ x, F x = ∑ s : Fin (dims i), ∑ b : (j : {j : ι // j ≠ i}) → Fin (dims j), F (glue1 i s b) := by
  rw [← Equiv.sum_comp (Equiv.piSplitAt i (fun j => Fin (dims j))).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun b _ => ?_))
  rw [glue1_eq]

lemma glue1_cond (i : ι) (s t : Fin (dims i)) (b c : (j : {j : ι // j ≠ i}) → Fin (dims j)) :
    (∀ j, j ≠ i → glue1 i s b j = glue1 i t c j) ↔ b = c := by
  constructor
  · intro h
    funext ⟨j, hj⟩
    have := h j hj
    rwa [glue1_ne i s b j hj, glue1_ne i t c j hj] at this
  · intro h j hj
    rw [glue1_ne i s b j hj, glue1_ne i t c j hj, h]

lemma siteOp_mulVec_glue (i : ι) (u : Matrix (Fin (dims i)) (Fin (dims i)) ℂ) (ψ : Cfg dims → ℂ)
    (s : Fin (dims i)) (b : (j : {j : ι // j ≠ i}) → Fin (dims j)) :
    (siteOp i u *ᵥ ψ) (glue1 i s b) = ∑ t, u s t * ψ (glue1 i t b) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_cfg i]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Finset.sum_eq_single b]
  · simp only [siteOp]
    rw [if_pos ((glue1_cond i s t b b).mpr rfl), glue1_at, glue1_at]
  · intro c _ hc
    simp only [siteOp]
    rw [if_neg (fun h => hc ((glue1_cond i s t b c).mp h).symm), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma expect_siteOp (i : ι) (u : Matrix (Fin (dims i)) (Fin (dims i)) ℂ) (ψ : Cfg dims → ℂ) :
    expect (siteOp i u) ψ = ∑ s, ∑ t, u s t * siteState ψ i t s := by
  unfold expect CollectivityEntanglement.inner
  rw [sum_cfg i]
  simp only [siteOp_mulVec_glue, siteState, Matrix.of_apply]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun b _ => ?_))
  ring

lemma siteOp_mul' (i : ι) (u v : Matrix (Fin (dims i)) (Fin (dims i)) ℂ) :
    siteOp i u * siteOp i v = siteOp i (u * v) := by
  rw [siteOp_eq, siteOp_eq, siteOp_eq, prodOp_mul]
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj; simp only [Function.update_self]
  · simp only [Function.update_of_ne hj, Matrix.one_mul]

lemma siteOp_ct (i : ι) (u : Matrix (Fin (dims i)) (Fin (dims i)) ℂ) :
    (siteOp i u)ᴴ = siteOp i uᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, siteOp]
  by_cases h : ∀ j, j ≠ i → x j = y j
  · have h' : ∀ j, j ≠ i → y j = x j := fun j hj => (h j hj).symm
    rw [if_pos h', if_pos h]
  · have h' : ¬ ∀ j, j ≠ i → y j = x j := fun h2 => h (fun j hj => (h2 j hj).symm)
    rw [if_neg h', if_neg h, star_zero]

lemma siteOp_one (i : ι) : siteOp (dims := dims) i 1 = 1 := by
  ext x y
  simp only [siteOp, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · by_cases h : ∀ j, j ≠ i → x j = y j
    · have : x i ≠ y i := by
        intro hi; apply hxy; funext j; by_cases hj : j = i
        · subst hj; exact hi
        · exact h j hj
      rw [if_pos h, if_neg this, if_neg hxy]
    · rw [if_neg h, if_neg hxy]

lemma siteOp_sub (i : ι) (u v : Matrix (Fin (dims i)) (Fin (dims i)) ℂ) :
    siteOp i (u - v) = siteOp i u - siteOp i v := by
  ext x y
  simp only [siteOp, Matrix.sub_apply]
  split_ifs <;> simp

lemma siteState_herm (ψ : Cfg dims → ℂ) (i : ι) : (siteState ψ i)ᴴ = siteState ψ i := by
  ext s t
  simp only [Matrix.conjTranspose_apply, siteState, Matrix.of_apply]
  rw [star_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [star_mul, star_star, mul_comm]

lemma siteState_psd (ψ : Cfg dims → ℂ) (i : ι) (x : Fin (dims i) → ℂ) :
    0 ≤ (cip x (siteState ψ i *ᵥ x)).re := by
  set c : ((j : {j : ι // j ≠ i}) → Fin (dims j)) → ℂ := fun b => ∑ s, star (x s) * ψ (glue1 i s b) with hc
  have h : cip x (siteState ψ i *ᵥ x) = ∑ b, c b * star (c b) := by
    unfold cip
    simp only [Matrix.mulVec, dotProduct, siteState, Matrix.of_apply, hc, star_sum, star_mul, star_star]
    simp only [Finset.mul_sum, Finset.sum_mul]
    calc ∑ s, ∑ t, ∑ b, star (x s) * (ψ (glue1 i s b) * star (ψ (glue1 i t b)) * x t)
        = ∑ s, ∑ b, ∑ t, star (x s) * (ψ (glue1 i s b) * star (ψ (glue1 i t b)) * x t) := by
          refine Finset.sum_congr rfl (fun s _ => ?_); rw [Finset.sum_comm]
      _ = ∑ b, ∑ s, ∑ t, star (x s) * (ψ (glue1 i s b) * star (ψ (glue1 i t b)) * x t) := by
          rw [Finset.sum_comm]
      _ = _ := by
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ => ?_))
          ring
  rw [h, Complex.re_sum]
  refine Finset.sum_nonneg (fun b _ => ?_)
  rw [Complex.star_def, Complex.mul_conj]
  simp [Complex.normSq_nonneg]

lemma siteState_trace (ψ : Cfg dims → ℂ) (i : ι) :
    ∑ s, siteState ψ i s s = ((nsq ψ : ℝ) : ℂ) := by
  simp only [siteState, Matrix.of_apply]
  unfold nsq
  push_cast
  rw [sum_cfg i (fun x => ((Complex.normSq (ψ x) : ℝ) : ℂ))]
  refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun b _ => ?_))
  rw [Complex.normSq_eq_conj_mul_self, Complex.star_def, mul_comm]

lemma gap_unitary {κ : Type*} [Fintype κ] [DecidableEq κ] (K : Matrix κ κ ℂ) (hK : K.IsHermitian)
    (ω : κ → ℂ) (E δ : ℝ) (hω : IsGappedGroundState K ω E δ) (W : Matrix κ κ ℂ) (hW : Wᴴ * W = 1) :
    δ * (1 - Complex.normSq (cip ω (W *ᵥ ω))) ≤ (expect (Wᴴ * K * W) ω).re - E := by
  have h := hlow_gen K hK ω E δ hω (W *ᵥ ω)
  have hnsqω : nsq ω = 1 := by rw [← vnorm_sq_nsq, hω.1]; norm_num
  have hn : nsq (W *ᵥ ω) = 1 := by
    rw [nsq_eq_re, cip_mulVec, Matrix.mulVec_mulVec, hW, Matrix.one_mulVec, ← nsq_eq_re, hnsqω]
  have hq : (cip (W *ᵥ ω) ((K - (E : ℂ) • 1) *ᵥ (W *ᵥ ω))).re = (expect (Wᴴ * K * W) ω).re - E := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, cip_sub_right, cip_smul_right]
    have e1 : cip (W *ᵥ ω) (K *ᵥ (W *ᵥ ω)) = expect (Wᴴ * K * W) ω := by
      symm
      unfold expect
      rw [← cip_eq_inner]
      calc cip ω ((Wᴴ * K * W) *ᵥ ω) = cip ω (Wᴴ *ᵥ (K *ᵥ (W *ᵥ ω))) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = cip (W *ᵥ ω) (K *ᵥ (W *ᵥ ω)) := by
            rw [cip_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [e1, cip_self, hn]
    simp
  rw [hn, hq] at h
  exact h

/-- A sign. -/
def sg {n : Type*} (ε : n → Bool) (a : n) : ℝ := if ε a then 1 else -1

lemma sg_sq {n : Type*} (ε : n → Bool) (a : n) : sg ε a * sg ε a = 1 := by
  unfold sg; split_ifs <;> norm_num

lemma sgn_sum {n : Type*} [Fintype n] [DecidableEq n] (a b : n) :
    ∑ ε : n → Bool, sg ε a * sg ε b = if a = b then (2 : ℝ) ^ (Fintype.card n) else 0 := by
  split_ifs with hab
  · subst hab
    simp only [sg_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      nsmul_eq_mul, mul_one]
    push_cast; ring
  · refine Finset.sum_involution (fun ε _ => Function.update ε a (!ε a)) ?_ ?_ ?_ ?_
    · intro ε _
      simp only [sg, Function.update_self, Function.update_of_ne (Ne.symm hab)]
      cases ε a <;> simp <;> split_ifs <;> norm_num
    · intro ε _ _ h
      have := congrFun h a
      rw [Function.update_self] at this
      cases hε : ε a <;> simp [hε] at this
    · intro ε _; exact Finset.mem_univ _
    · intro ε _
      funext x
      by_cases hx : x = a
      · subst hx; simp
      · simp [Function.update_of_ne hx]

lemma sign_avg {n : Type*} [Fintype n] [DecidableEq n] (lam : n → ℝ) :
    ∑ ε : n → Bool, (∑ a, sg ε a * lam a) ^ 2 = (2 : ℝ) ^ (Fintype.card n) * ∑ a, lam a ^ 2 := by
  have hsq : ∀ ε : n → Bool, (∑ a, sg ε a * lam a) ^ 2 =
      ∑ a, ∑ b, (sg ε a * sg ε b) * (lam a * lam b) := by
    intro ε
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_)); ring
  rw [Finset.sum_congr rfl (fun ε _ => hsq ε), Finset.sum_comm]
  have h2 : ∀ a, ∑ ε : n → Bool, ∑ b, (sg ε a * sg ε b) * (lam a * lam b) =
      (2 : ℝ) ^ (Fintype.card n) * lam a ^ 2 := by
    intro a
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, sgn_sum]
    rw [Finset.sum_eq_single a]
    · rw [if_pos rfl]; ring
    · intro b _ hb; rw [if_neg (Ne.symm hb), zero_mul]
    · intro h; exact absurd (Finset.mem_univ a) h
  rw [Finset.sum_congr rfl (fun a _ => h2 a), ← Finset.mul_sum]

lemma lamMax_ge {τ : Type*} [Fintype τ] [DecidableEq τ] {M : Matrix τ τ ℂ} (hM : M.IsHermitian) (a : τ) :
    hM.eigenvalues a ≤ lamMax M := by
  have hpos : 0 < Fintype.card τ := Fintype.card_pos_iff.mpr ⟨a⟩
  have hlm : lamMax M = hM.eigenvalues₀ ⟨0, hpos⟩ := by
    unfold lamMax
    rw [specAsc_eq hM, List.getLast?_reverse]
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card τ = m + 1 := ⟨Fintype.card τ - 1, by omega⟩
    have : (List.ofFn hM.eigenvalues₀).head? = some (hM.eigenvalues₀ ⟨0, hpos⟩) := by
      rw [List.head?_eq_getElem?, List.getElem?_ofFn]
      simp [hpos]
    rw [this]
    rfl
  rw [hlm]
  unfold Matrix.IsHermitian.eigenvalues
  apply hM.eigenvalues₀_antitone
  show (0 : ℕ) ≤ _
  exact Nat.zero_le _

lemma eig_nonneg_of_psd {τ : Type*} [Fintype τ] [DecidableEq τ] {M : Matrix τ τ ℂ} (hM : M.IsHermitian)
    (hpsd : ∀ x, 0 ≤ (cip x (M *ᵥ x)).re) (a : τ) : 0 ≤ hM.eigenvalues a := by
  have h := rayleigh hM (uvec hM a)
  rw [Ustar_uvec] at h
  have e : ∑ i, hM.eigenvalues i * Complex.normSq ((Pi.single a (1 : ℂ) : τ → ℂ) i) = hM.eigenvalues a := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [Pi.single_apply, hb]
    · intro h; exact absurd (Finset.mem_univ a) h
  rw [e] at h
  rw [← h]
  exact hpsd _

lemma trace_conj {τ : Type*} [Fintype τ] [DecidableEq τ] (U : Matrix τ τ ℂ) (hU : Uᴴ * U = 1) (d : τ → ℂ) :
    Matrix.trace (U * Matrix.diagonal d * Uᴴ) = ∑ a, d a := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.trace_diagonal]

end A4P6

set_option maxHeartbeats 4000000 in
open A4CL6 A4CL7 A4CL3 A4P6 in
theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] {dims : ι → ℕ} (K : Op dims)
    (hK : K.IsHermitian) (ω : Vec dims) (E δ : ℝ) (hδ : 0 < δ) (hω : IsGappedGroundState K ω E δ)
    (i0 : ι) (e0 : Fin (dims i0) → ℂ) (he0 : IsTopEigvec (siteState ω i0) e0) (A : ℝ) :
    let p0 := lamMax (siteState ω i0)
    let q := 1 - p0
    let P : Op dims := siteOp i0 (Ploc e0)
    let u0 : Op dims := P - (1 - P)
    let δrefl := (expect (u0ᴴ * K * u0) ω).re - E
    (δrefl ≤ A * Real.sqrt q → 1 / 2 ≤ p0 →
        q ≤ A ^ 2 / (4 * δ ^ 2) ∧ δrefl ≤ A ^ 2 / (2 * δ)) ∧
    ((∀ U : Matrix (Fin (dims i0)) (Fin (dims i0)) ℂ, U ∈ Matrix.unitaryGroup (Fin (dims i0)) ℂ →
        U * siteState ω i0 = siteState ω i0 * U →
        0 ≤ (expect ((siteOp i0 U)ᴴ * K * siteOp i0 U) ω).re - E ∧
        (expect ((siteOp i0 U)ᴴ * K * siteOp i0 U) ω).re - E ≤ A) →
      A < δ / 2 → 1 / 2 < p0) := by
  intro p0 q P u0 δrefl
  obtain ⟨he0n, he0ev⟩ := he0
  set ρ := siteState ω i0 with hρ
  have hnsqω : nsq ω = 1 := by rw [← vnorm_sq_nsq, hω.1]; norm_num
  have hPh : Pᴴ = P := by
    show (siteOp i0 (Ploc e0))ᴴ = siteOp i0 (Ploc e0)
    rw [siteOp_ct, Ploc_herm]
  have hPi : P * P = P := by
    show siteOp i0 (Ploc e0) * siteOp i0 (Ploc e0) = siteOp i0 (Ploc e0)
    rw [siteOp_mul', Ploc_idem e0 he0n]
  -- ⟨ω|P|ω⟩ = p0
  have hexpP : expect P ω = (p0 : ℂ) := by
    show expect (siteOp i0 (Ploc e0)) ω = _
    rw [expect_siteOp]
    simp only [Ploc, CollectivityEntanglement.ketbra]
    have h1 : ∀ t, ∑ s, ρ t s * e0 s = (p0 : ℂ) * e0 t := by
      intro t
      have := congrFun he0ev t
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
      exact this
    calc ∑ s, ∑ t, e0 s * star (e0 t) * siteState ω i0 t s
        = ∑ t, star (e0 t) * ∑ s, ρ t s * e0 s := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun t _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun s _ => ?_)
          rw [hρ]; ring
      _ = ∑ t, (p0 : ℂ) * (star (e0 t) * e0 t) := by
          refine Finset.sum_congr rfl (fun t _ => ?_)
          rw [h1 t]; ring
      _ = (p0 : ℂ) := by
          rw [← Finset.mul_sum]
          have := unit_sum e0 he0n
          rw [this, mul_one]
  -- p0 = ‖Pω‖²
  have hp0nsq : p0 = nsq (P *ᵥ ω) := by
    have h1 : expect P ω = ((nsq (P *ᵥ ω) : ℝ) : ℂ) := by
      unfold expect
      rw [← cip_eq_inner]
      calc cip ω (P *ᵥ ω) = cip ω (P *ᵥ (P *ᵥ ω)) := by rw [Matrix.mulVec_mulVec, hPi]
        _ = cip (P *ᵥ ω) (P *ᵥ ω) := by rw [cip_mulVec, hPh]
        _ = ((nsq (P *ᵥ ω) : ℝ) : ℂ) := cip_self _
    rw [hexpP] at h1
    exact_mod_cast h1
  have hp0le : p0 ≤ 1 := by
    have hsplit : ω = P *ᵥ ω + (1 - P) *ᵥ ω := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
    have hcross : cip (P *ᵥ ω) ((1 - P) *ᵥ ω) = 0 := by
      rw [cip_mulVec, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh, Matrix.mulVec_mulVec,
        Matrix.sub_mul, Matrix.one_mul, hPi, sub_self, Matrix.zero_mulVec]
      simp [cip]
    have hcross' : cip ((1 - P) *ᵥ ω) (P *ᵥ ω) = 0 := by
      rw [cip_swap, hcross, star_zero]
    have h1 : nsq ω = nsq (P *ᵥ ω) + nsq ((1 - P) *ᵥ ω) := by
      rw [nsq_eq_re, nsq_eq_re, nsq_eq_re]
      conv_lhs => rw [hsplit]
      rw [cip_add_left', cip_add_right', cip_add_right', hcross, hcross']
      simp
    have := nsq_nonneg ((1 - P) *ᵥ ω)
    rw [hp0nsq]; linarith
  have hp0ge : 0 ≤ p0 := by rw [hp0nsq]; exact nsq_nonneg _
  have hu0h : u0ᴴ = u0 := by
    show (P - (1 - P))ᴴ = P - (1 - P)
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh]
  have hu0u : u0ᴴ * u0 = 1 := by
    rw [hu0h]
    show (P - (1 - P)) * (P - (1 - P)) = 1
    rw [show (P - (1 - P)) * (P - (1 - P)) = 1 + 4 * (P * P - P) by noncomm_ring, hPi, sub_self,
      mul_zero, add_zero]
  have hexpu0 : cip ω (u0 *ᵥ ω) = ((2 * p0 - 1 : ℝ) : ℂ) := by
    show cip ω ((P - (1 - P)) *ᵥ ω) = _
    have h1 : cip ω (P *ᵥ ω) = (p0 : ℂ) := hexpP
    have h2 : cip ω ω = 1 := by rw [cip_self, hnsqω]; simp
    rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, cip_sub_right, cip_sub_right, h1, h2]
    push_cast; ring
  have hkey : δ * (1 - (2 * p0 - 1) ^ 2) ≤ δrefl := by
    have h := gap_unitary K hK ω E δ hω u0 hu0u
    rw [hexpu0, Complex.normSq_ofReal] at h
    have : (2 * p0 - 1) ^ 2 = (2 * p0 - 1) * (2 * p0 - 1) := sq _
    rw [this]
    exact h
  have hq0 : 0 ≤ q := by show 0 ≤ 1 - p0; linarith
  refine ⟨?_, ?_⟩
  · intro hA hp
    have hq12 : q ≤ 1 / 2 := by show 1 - p0 ≤ 1 / 2; linarith
    have hkey' : 2 * δ * q ≤ δrefl := by
      have e : 1 - (2 * p0 - 1) ^ 2 = 4 * p0 * q := by show _ = 4 * p0 * (1 - p0); ring
      rw [e] at hkey
      have : 2 * δ * q ≤ δ * (4 * p0 * q) := by
        have : 2 * q ≤ 4 * p0 * q := by nlinarith
        nlinarith
      linarith
    have hsq := Real.sq_sqrt hq0
    have hs0 := Real.sqrt_nonneg q
    rcases eq_or_lt_of_le hq0 with h0 | hpos
    · rw [← h0]
      refine ⟨by positivity, ?_⟩
      rw [← h0, Real.sqrt_zero, mul_zero] at hA
      have : 0 ≤ A ^ 2 / (2 * δ) := by positivity
      linarith
    · have hspos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hpos
      have h1 : 2 * δ * Real.sqrt q ≤ A := by
        have : 2 * δ * q ≤ A * Real.sqrt q := le_trans hkey' hA
        rw [← hsq] at this
        have : (2 * δ * Real.sqrt q) * Real.sqrt q ≤ A * Real.sqrt q := by nlinarith
        exact le_of_mul_le_mul_right this hspos
      have hA0 : 0 ≤ A := le_trans (by positivity) h1
      have h2 : Real.sqrt q ≤ A / (2 * δ) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      refine ⟨?_, ?_⟩
      · rw [← hsq]
        have : Real.sqrt q ^ 2 ≤ (A / (2 * δ)) ^ 2 := pow_le_pow_left₀ hs0 h2 2
        calc Real.sqrt q ^ 2 ≤ (A / (2 * δ)) ^ 2 := this
          _ = A ^ 2 / (4 * δ ^ 2) := by ring
      · calc δrefl ≤ A * Real.sqrt q := hA
          _ ≤ A * (A / (2 * δ)) := mul_le_mul_of_nonneg_left h2 hA0
          _ = A ^ 2 / (2 * δ) := by ring
  · intro hU hAδ
    have hρH : ρ.IsHermitian := siteState_herm ω i0
    set U := Umat hρH with hUdef
    set lam := hρH.eigenvalues with hlam
    have hspec : ρ = U * Matrix.diagonal (fun a => ((lam a : ℝ) : ℂ)) * Uᴴ := spec_A hρH
    have hUU : Uᴴ * U = 1 := star_mul_U hρH
    have hUU' : U * Uᴴ = 1 := U_mul_star hρH
    -- the gap inequality for every sign pattern
    have hε : ∀ ε : Fin (dims i0) → Bool, δ * (1 - (∑ a, sg ε a * lam a) ^ 2) ≤ A := by
      intro ε
      set Uε := U * Matrix.diagonal (fun a => ((sg ε a : ℝ) : ℂ)) * Uᴴ with hUε
      have hUεh : Uεᴴ = Uε := diag_herm U (sg ε)
      have hUεu : Uε * Uε = 1 := by
        rw [hUε, diag_mul_diag U hUU]
        have : (fun a => ((sg ε a : ℝ) : ℂ) * ((sg ε a : ℝ) : ℂ)) = fun _ => (1 : ℂ) := by
          funext a; rw [← Complex.ofReal_mul, sg_sq]; simp
        rw [this, Matrix.diagonal_one, Matrix.mul_one, hUU']
      have hmem : Uε ∈ Matrix.unitaryGroup (Fin (dims i0)) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hUεh, hUεu]
      have hcomm : Uε * ρ = ρ * Uε := by
        rw [hspec, hUε, diag_mul_diag U hUU, diag_mul_diag U hUU]
        have : (fun i => ((sg ε i : ℝ) : ℂ) * ((lam i : ℝ) : ℂ)) =
            (fun i => ((lam i : ℝ) : ℂ) * ((sg ε i : ℝ) : ℂ)) := by funext i; ring
        rw [this]
      have hexpW : expect (siteOp i0 Uε) ω = ((∑ a, sg ε a * lam a : ℝ) : ℂ) := by
        rw [expect_siteOp]
        have e1 : ∑ s, ∑ t, Uε s t * siteState ω i0 t s = Matrix.trace (Uε * ρ) := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hρ]
        rw [e1, hspec, hUε, diag_mul_diag U hUU, trace_conj U hUU]
        push_cast
        rfl
      set W := siteOp i0 Uε with hW
      have hWW : Wᴴ * W = 1 := by
        rw [hW, siteOp_ct, siteOp_mul', hUεh, hUεu, siteOp_one]
      have hg := gap_unitary K hK ω E δ hω W hWW
      have hcipW : cip ω (W *ᵥ ω) = ((∑ a, sg ε a * lam a : ℝ) : ℂ) := hexpW
      rw [hcipW, Complex.normSq_ofReal] at hg
      have hA' := (hU Uε hmem hcomm).2
      rw [sq]
      linarith
    -- average over sign patterns
    have havg := sign_avg lam
    have hsum : ∑ ε : Fin (dims i0) → Bool, δ * (1 - (∑ a, sg ε a * lam a) ^ 2) ≤
        ∑ ε : Fin (dims i0) → Bool, A := Finset.sum_le_sum (fun ε _ => hε ε)
    have hcard : (∑ ε : Fin (dims i0) → Bool, (1 : ℝ)) = (2 : ℝ) ^ (Fintype.card (Fin (dims i0))) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul,
        mul_one]
      push_cast; ring
    have hL : ∑ ε : Fin (dims i0) → Bool, δ * (1 - (∑ a, sg ε a * lam a) ^ 2) =
        δ * ((2 : ℝ) ^ (Fintype.card (Fin (dims i0))) - (2 : ℝ) ^ (Fintype.card (Fin (dims i0))) *
          ∑ a, lam a ^ 2) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hcard, havg]
    have hR : ∑ ε : Fin (dims i0) → Bool, A = A * (2 : ℝ) ^ (Fintype.card (Fin (dims i0))) := by
      rw [← hcard, Finset.mul_sum, mul_one]
    rw [hL, hR] at hsum
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (Fintype.card (Fin (dims i0))) := by positivity
    have hsq_lb : 1 - A / δ ≤ ∑ a, lam a ^ 2 := by
      have : δ * (1 - ∑ a, lam a ^ 2) ≤ A := by
        have e : δ * ((2 : ℝ) ^ (Fintype.card (Fin (dims i0))) - (2 : ℝ) ^ (Fintype.card (Fin (dims i0))) *
            ∑ a, lam a ^ 2) = (2 : ℝ) ^ (Fintype.card (Fin (dims i0))) * (δ * (1 - ∑ a, lam a ^ 2)) := by ring
        rw [e, mul_comm A] at hsum
        exact le_of_mul_le_mul_left hsum h2pos
      have h4 : 1 - ∑ a, lam a ^ 2 ≤ A / δ := by
        rw [le_div_iff₀ hδ]; linarith [this]
      linarith
    -- spectral facts
    have hnonneg : ∀ a, 0 ≤ lam a := eig_nonneg_of_psd hρH (siteState_psd ω i0)
    have hle : ∀ a, lam a ≤ p0 := fun a => lamMax_ge hρH a
    have htr : ∑ a, lam a = 1 := by
      have e1 : Matrix.trace ρ = ((∑ a, lam a : ℝ) : ℂ) := by
        conv_lhs => rw [hspec]
        rw [trace_conj U hUU]
        push_cast; rfl
      have e2 : Matrix.trace ρ = ((nsq ω : ℝ) : ℂ) := by
        rw [hρ]; exact siteState_trace ω i0
      rw [e1, hnsqω] at e2
      exact_mod_cast e2
    have hsq_ub : ∑ a, lam a ^ 2 ≤ p0 := by
      calc ∑ a, lam a ^ 2 ≤ ∑ a, p0 * lam a := Finset.sum_le_sum (fun a _ => by
            rw [sq]; exact mul_le_mul_of_nonneg_right (hle a) (hnonneg a))
        _ = p0 := by rw [← Finset.mul_sum, htr, mul_one]
    have hAδ' : A / δ < 1 / 2 := by rw [div_lt_iff₀ hδ]; linarith
    linarith
