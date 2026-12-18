-- Prove2me | solution 1 for CollectivityEntanglement.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:09:07.94315+00:00
-- url     : https://prove2.me/submissions/0f55dbb5-2467-4ee6-8082-ec1270bc8c6b

import Mathlib
import Definitions.hex_07.hex_00.Def_CollectivityEntanglement_Hamiltonian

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

end A4CL3

namespace A4CL8

open A4CL6 A4CL7 A4CL3

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {dims : ι → ℕ}

lemma siteOp_comm (l m : ι) (hlm : l ≠ m) (a : Matrix (Fin (dims l)) (Fin (dims l)) ℂ)
    (b : Matrix (Fin (dims m)) (Fin (dims m)) ℂ) :
    siteOp l a * siteOp m b = siteOp m b * siteOp l a := by
  rw [siteOp_eq, siteOp_eq, prodOp_mul, prodOp_mul]
  congr 1
  funext j
  by_cases hj : j = l
  · subst hj
    rw [Function.update_self, Function.update_of_ne hlm, Matrix.mul_one, Matrix.one_mul]
  · by_cases hjm : j = m
    · subst hjm
      rw [Function.update_self, Function.update_of_ne hj, Matrix.mul_one, Matrix.one_mul]
    · rw [Function.update_of_ne hj, Function.update_of_ne hjm, Matrix.one_mul]

/-- Operators supported on `Z` commute with one-site operators outside `Z`. -/
lemma supported_comm (O : Op dims) (Z : Finset ι) (hO : IsSupportedOn O Z) (l : ι) (hl : l ∉ Z)
    (a : Matrix (Fin (dims l)) (Fin (dims l)) ℂ) : O * siteOp l a = siteOp l a * O := by
  obtain ⟨oZ, hoZ⟩ := hO
  ext x y
  rw [Matrix.mul_apply, Matrix.mul_apply]
  -- the unique contributing intermediate configurations
  rw [Finset.sum_eq_single (Function.update y l (x l)), Finset.sum_eq_single (Function.update x l (y l))]
  · rw [hoZ, hoZ]
    simp only [siteOp]
    have hr1 : restrict Z (Function.update y l (x l)) = restrict Z y := by
      funext ⟨j, hj⟩
      simp only [restrict]
      rw [Function.update_of_ne (show j ≠ l from fun h => hl (h ▸ hj))]
    have hr2 : restrict Z (Function.update x l (y l)) = restrict Z x := by
      funext ⟨j, hj⟩
      simp only [restrict]
      rw [Function.update_of_ne (show j ≠ l from fun h => hl (h ▸ hj))]
    rw [hr1, hr2]
    by_cases hc : ∀ j, j ∉ Z → j ≠ l → x j = y j
    · have c1 : ∀ j, j ∉ Z → x j = Function.update y l (x l) j := by
        intro j hj
        by_cases hjl : j = l
        · subst hjl; rw [Function.update_self]
        · rw [Function.update_of_ne hjl]; exact hc j hj hjl
      have c2 : ∀ j, j ≠ l → Function.update y l (x l) j = y j := by
        intro j hjl; rw [Function.update_of_ne hjl]
      have c3 : ∀ j, j ≠ l → x j = Function.update x l (y l) j := by
        intro j hjl; rw [Function.update_of_ne hjl]
      have c4 : ∀ j, j ∉ Z → Function.update x l (y l) j = y j := by
        intro j hj
        by_cases hjl : j = l
        · subst hjl; rw [Function.update_self]
        · rw [Function.update_of_ne hjl]; exact hc j hj hjl
      rw [if_pos c1, if_pos c2, if_pos c3, if_pos c4, Function.update_self, Function.update_self]
      ring
    · push Not at hc
      obtain ⟨j, hjZ, hjl, hne⟩ := hc
      have n1 : ¬ ∀ j, j ∉ Z → x j = Function.update y l (x l) j := by
        intro h; apply hne; rw [h j hjZ, Function.update_of_ne hjl]
      have n2 : ¬ ∀ j, j ∉ Z → Function.update x l (y l) j = y j := by
        intro h; apply hne; rw [← h j hjZ, Function.update_of_ne hjl]
      rw [if_neg n1, if_neg n2]
      ring
  · intro w _ hw
    simp only [siteOp]
    by_cases h1 : ∀ j, j ≠ l → x j = w j
    · rw [if_pos h1, hoZ]
      by_cases h2 : ∀ j, j ∉ Z → w j = y j
      · exfalso; apply hw
        funext j
        by_cases hjl : j = l
        · subst hjl; rw [Function.update_self]; exact h2 j hl
        · rw [Function.update_of_ne hjl]; exact (h1 j hjl).symm
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro w _ hw
    simp only [siteOp]
    by_cases h1 : ∀ j, j ≠ l → w j = y j
    · rw [if_pos h1, hoZ]
      by_cases h2 : ∀ j, j ∉ Z → x j = w j
      · exfalso; apply hw
        funext j
        by_cases hjl : j = l
        · subst hjl; rw [Function.update_self]; exact (h2 j hl).symm
        · rw [Function.update_of_ne hjl]; exact h1 j hjl
      · rw [if_neg h2, zero_mul]
    · rw [if_neg h1, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

section Norms

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

lemma opN_mul (A B : Matrix κ κ ℂ) : opNorm (A * B) ≤ opNorm A * opNorm B := by
  unfold CollectivityEntanglement.opNorm; rw [map_mul]; exact norm_mul_le _ _

lemma opN_add (A B : Matrix κ κ ℂ) : opNorm (A + B) ≤ opNorm A + opNorm B := by
  unfold CollectivityEntanglement.opNorm; rw [map_add]; exact norm_add_le _ _

lemma opN_sub (A B : Matrix κ κ ℂ) : opNorm (A - B) ≤ opNorm A + opNorm B := by
  unfold CollectivityEntanglement.opNorm; rw [map_sub]; exact norm_sub_le _ _

lemma opN_smul (c : ℂ) (A : Matrix κ κ ℂ) : opNorm (c • A) = ‖c‖ * opNorm A := by
  unfold CollectivityEntanglement.opNorm; rw [map_smul, norm_smul]

lemma opN_sum {β : Type*} (s : Finset β) (A : β → Matrix κ κ ℂ) :
    opNorm (∑ i ∈ s, A i) ≤ ∑ i ∈ s, opNorm (A i) := by
  unfold CollectivityEntanglement.opNorm; rw [map_sum]; exact norm_sum_le _ _

lemma opN_nonneg (A : Matrix κ κ ℂ) : 0 ≤ opNorm A := norm_nonneg _

/-- The double commutator `[X, [k, X]]`. -/
def dc (X k : Matrix κ κ ℂ) : Matrix κ κ ℂ := X * (k * X - X * k) - (k * X - X * k) * X

lemma dc_norm (X k : Matrix κ κ ℂ) : opNorm (dc X k) ≤ 4 * opNorm X ^ 2 * opNorm k := by
  unfold dc
  have e : X * (k * X - X * k) - (k * X - X * k) * X = (X * k * X - X * X * k) - (k * X * X - X * k * X) := by
    noncomm_ring
  rw [e]
  have h1 : ∀ P Q R : Matrix κ κ ℂ, opNorm (P * Q * R) ≤ opNorm P * opNorm Q * opNorm R := by
    intro P Q R
    refine le_trans (opN_mul _ _) ?_
    exact mul_le_mul_of_nonneg_right (opN_mul _ _) (opN_nonneg _)
  have hX := opN_nonneg X
  have hk := opN_nonneg k
  calc opNorm ((X * k * X - X * X * k) - (k * X * X - X * k * X))
      ≤ (opNorm (X * k * X) + opNorm (X * X * k)) + (opNorm (k * X * X) + opNorm (X * k * X)) :=
        le_trans (opN_sub _ _) (add_le_add (opN_sub _ _) (opN_sub _ _))
    _ ≤ (opNorm X * opNorm k * opNorm X + opNorm X * opNorm X * opNorm k) +
        (opNorm k * opNorm X * opNorm X + opNorm X * opNorm k * opNorm X) := by
        gcongr <;> exact h1 _ _ _
    _ = 4 * opNorm X ^ 2 * opNorm k := by ring

lemma dc_add (X k1 k2 : Matrix κ κ ℂ) : dc X (k1 + k2) = dc X k1 + dc X k2 := by
  unfold dc; noncomm_ring

lemma dc_smul (X k : Matrix κ κ ℂ) (c : ℂ) : dc X (c • k) = c • dc X k := by
  unfold dc
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub, Matrix.mul_sub, Matrix.sub_mul]

lemma dc_sum {β : Type*} (X : Matrix κ κ ℂ) (s : Finset β) (k : β → Matrix κ κ ℂ) :
    dc X (∑ i ∈ s, k i) = ∑ i ∈ s, dc X (k i) := by
  induction s using Finset.induction_on with
  | empty => simp [dc]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dc_add, ih]

lemma dc_local (AZ AR k : Matrix κ κ ℂ) (h1 : k * AR = AR * k) (h2 : AZ * AR = AR * AZ) :
    dc (AZ + AR) k = dc AZ k := by
  unfold dc
  have e1 : k * (AZ + AR) - (AZ + AR) * k = k * AZ - AZ * k := by
    rw [Matrix.mul_add, Matrix.add_mul, h1]; abel
  have e2 : AR * (k * AZ - AZ * k) = (k * AZ - AZ * k) * AR := by
    have a1 : AR * (k * AZ) = (k * AZ) * AR := by
      rw [← Matrix.mul_assoc, ← h1, Matrix.mul_assoc, ← h2, Matrix.mul_assoc]
    have a2 : AR * (AZ * k) = (AZ * k) * AR := by
      rw [← Matrix.mul_assoc, ← h2, Matrix.mul_assoc, ← h1, ← Matrix.mul_assoc]
    rw [Matrix.mul_sub, Matrix.sub_mul, a1, a2]
  rw [e1, Matrix.add_mul, Matrix.mul_add, e2]
  abel

end Norms

end A4CL8

set_option maxHeartbeats 4000000 in
open A4CL6 A4CL7 A4CL3 A4CL8 in
theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] {dims : ι → ℕ} (k : TwoLocal dims)
    (hk : k.IsValid) (ω : Vec dims) (E δ g : ℝ) (hδ : 0 < δ)
    (hω : IsGappedGroundState k.ham ω E δ)
    (hg : ∀ i, opNorm (k.h1 i) + ∑ j ∈ (Finset.univ.filter fun j => j ≠ i), opNorm (k.h2 i j) ≤ g)
    (a : (i : ι) → Matrix (Fin (dims i)) (Fin (dims i)) ℂ) (ha : ∀ i, (a i).IsHermitian) :
    δ * variance (∑ i, siteOp i (a i)) ω ≤ 4 * g * ∑ i, opNorm (siteOp (dims := dims) i (a i)) ^ 2 := by
  obtain ⟨hk1, hk2sym, hk2, hk2diag⟩ := hk
  set s : ι → Op dims := fun i => siteOp i (a i) with hs
  set A : Op dims := ∑ i, s i with hA
  set n : ι → ℝ := fun i => opNorm (s i) with hn
  set K := k.ham with hK
  have hsH : ∀ i, (s i)ᴴ = s i := by
    intro i
    simp only [hs]
    rw [siteOp_eq]
    apply prodOp_herm
    intro j
    by_cases hj : j = i
    · subst hj; rw [Function.update_self]; exact (ha j).eq
    · rw [Function.update_of_ne hj]; exact Matrix.conjTranspose_one
  have hAH : Aᴴ = A := by
    rw [hA, Matrix.conjTranspose_sum]; exact Finset.sum_congr rfl (fun i _ => hsH i)
  have hKH : K.IsHermitian := by
    show (k.ham)ᴴ = k.ham
    unfold TwoLocal.ham
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_sum]
    congr 1
    · exact Finset.sum_congr rfl (fun i _ => (hk1 i).1.eq)
    · have : star (1 / 2 : ℂ) = 1 / 2 := by simp
      rw [this]
      congr 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      exact (hk2 i j (Ne.symm (Finset.mem_filter.mp hj).2)).1.eq
  -- step 1: variance
  have hlow := hlow_gen K hKH ω E δ hω (A *ᵥ ω)
  have hexpAA : nsq (A *ᵥ ω) = (expect (A * A) ω).re := by
    rw [nsq_eq_re]
    unfold expect
    rw [← cip_eq_inner, ← Matrix.mulVec_mulVec, cip_mulVec ω A, hAH]
  have hswap : cip ω (A *ᵥ ω) = star (cip ω (A *ᵥ ω)) := by
    calc cip ω (A *ᵥ ω) = cip (A *ᵥ ω) ω := by rw [cip_mulVec ω A, hAH]
      _ = star (cip ω (A *ᵥ ω)) := cip_swap _ _
  have him : (cip ω (A *ᵥ ω)).im = 0 := by
    have := congrArg Complex.im hswap
    rw [Complex.star_def, Complex.conj_im] at this
    linarith
  have hnsq2 : Complex.normSq (cip ω (A *ᵥ ω)) = ((expect A ω).re) ^ 2 := by
    rw [Complex.normSq_apply, him, mul_zero, add_zero, sq]
    rfl
  have hvar : δ * variance A ω ≤ (cip (A *ᵥ ω) ((K - (E : ℂ) • 1) *ᵥ (A *ᵥ ω))).re := by
    unfold variance
    rw [← hexpAA, ← hnsq2]
    exact hlow
  -- step 2: double commutator
  set Kt : Op dims := K - (E : ℂ) • 1 with hKt
  have hKtω : Kt *ᵥ ω = 0 := by
    rw [hKt, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hω.2.1, sub_self]
  have hKtH : Ktᴴ = Kt := by
    rw [hKt, Matrix.conjTranspose_sub, hKH.eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    simp
  have hdcE : dc A K = dc A Kt := by
    have : K = Kt + (E : ℂ) • 1 := by rw [hKt]; abel
    rw [this, dc_add, dc_smul]
    have : dc A 1 = 0 := by unfold dc; simp
    rw [this, smul_zero, add_zero]
  have hstep2 : (cip (A *ᵥ ω) (Kt *ᵥ (A *ᵥ ω))).re = (1 / 2) * (cip ω (dc A K *ᵥ ω)).re := by
    have e1 : cip (A *ᵥ ω) (Kt *ᵥ (A *ᵥ ω)) = cip ω ((A * Kt * A) *ᵥ ω) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, cip_mulVec ω A, hAH]
    have e2 : cip ω (dc A Kt *ᵥ ω) = 2 * cip ω ((A * Kt * A) *ᵥ ω) := by
      unfold dc
      have e3 : A * (Kt * A - A * Kt) - (Kt * A - A * Kt) * A =
          (A * Kt * A + A * Kt * A) - (A * A * Kt + Kt * (A * A)) := by noncomm_ring
      rw [e3, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.add_mulVec, cip_sub_right, cip_add_right',
        cip_add_right']
      have z1 : cip ω ((A * A * Kt) *ᵥ ω) = 0 := by
        rw [← Matrix.mulVec_mulVec, hKtω]; simp [cip]
      have z2 : cip ω ((Kt * (A * A)) *ᵥ ω) = 0 := by
        rw [← Matrix.mulVec_mulVec, cip_mulVec ω Kt, hKtH, hKtω]; simp [cip]
      rw [z1, z2]
      ring
    rw [e1, hdcE, e2]
    simp
  -- step 3: bound by the operator norm
  have hωn : vnorm ω = 1 := hω.1
  have hstep3 : (cip ω (dc A K *ᵥ ω)).re ≤ opNorm (dc A K) := by
    refine le_trans (Complex.re_le_norm _) ?_
    refine le_trans (norm_cip_le' _ _) ?_
    rw [hωn, one_mul]
    refine le_trans (vnorm_mulVec_le' _ _) ?_
    rw [hωn, mul_one]
  -- step 4: locality
  have hloc1 : ∀ i, dc A (k.h1 i) = dc (s i) (k.h1 i) := by
    intro i
    have hsplit : A = s i + ∑ l ∈ Finset.univ.erase i, s l := by
      rw [hA]; exact (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    rw [hsplit]
    apply dc_local
    · rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun l hl => ?_)
      exact supported_comm (k.h1 i) {i} (hk1 i).2 l (by simpa using Finset.ne_of_mem_erase hl) (a l)
    · rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun l hl => ?_)
      exact siteOp_comm i l (Ne.symm (Finset.ne_of_mem_erase hl)) (a i) (a l)
  have hloc2 : ∀ i j, i ≠ j → dc A (k.h2 i j) = dc (s i + s j) (k.h2 i j) := by
    intro i j hij
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
    have hsplit : A = (s i + s j) + ∑ l ∈ (Finset.univ.erase i).erase j, s l := by
      rw [hA, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ hj]
      abel
    rw [hsplit]
    apply dc_local
    · rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun l hl => ?_)
      have hl1 : l ≠ j := Finset.ne_of_mem_erase hl
      have hl2 : l ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)
      exact supported_comm (k.h2 i j) {i, j} (hk2 i j hij).2 l (by simp [hl1, hl2]) (a l)
    · rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun l hl => ?_)
      have hl1 : l ≠ j := Finset.ne_of_mem_erase hl
      have hl2 : l ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)
      rw [Matrix.add_mul, Matrix.mul_add]
      rw [show s i * s l = s l * s i from siteOp_comm i l (Ne.symm hl2) (a i) (a l),
        show s j * s l = s l * s j from siteOp_comm j l (Ne.symm hl1) (a j) (a l)]
  have hdcK : dc A K = ∑ i, dc A (k.h1 i) +
      (1 / 2 : ℂ) • ∑ i, ∑ j ∈ (Finset.univ.filter fun j => j ≠ i), dc A (k.h2 i j) := by
    rw [hK]
    unfold TwoLocal.ham
    rw [dc_add, dc_sum, dc_smul, dc_sum]
    congr 2
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [dc_sum]
  set hh : ι → ℝ := fun i => opNorm (k.h1 i) with hhh
  set J : ι → ι → ℝ := fun i j => opNorm (k.h2 i j) with hJ
  have hn0 : ∀ i, 0 ≤ n i := fun i => opN_nonneg _
  have hh0 : ∀ i, 0 ≤ hh i := fun i => opN_nonneg _
  have hJ0 : ∀ i j, 0 ≤ J i j := fun i j => opN_nonneg _
  have hb1 : ∀ i, opNorm (dc A (k.h1 i)) ≤ 4 * n i ^ 2 * hh i := by
    intro i; rw [hloc1 i]; exact dc_norm _ _
  have hb2 : ∀ i j, j ∈ (Finset.univ.filter fun j => j ≠ i) →
      opNorm (dc A (k.h2 i j)) ≤ 8 * (n i ^ 2 + n j ^ 2) * J i j := by
    intro i j hj
    have hij : i ≠ j := Ne.symm (Finset.mem_filter.mp hj).2
    rw [hloc2 i j hij]
    refine le_trans (dc_norm _ _) ?_
    have h1 : opNorm (s i + s j) ≤ n i + n j := opN_add _ _
    have h2 : opNorm (s i + s j) ^ 2 ≤ (n i + n j) ^ 2 :=
      pow_le_pow_left₀ (opN_nonneg _) h1 2
    have h3 : (n i + n j) ^ 2 ≤ 2 * (n i ^ 2 + n j ^ 2) := by nlinarith [sq_nonneg (n i - n j)]
    have h4 := hJ0 i j
    calc 4 * opNorm (s i + s j) ^ 2 * opNorm (k.h2 i j) ≤ 4 * (2 * (n i ^ 2 + n j ^ 2)) * J i j := by
          apply mul_le_mul_of_nonneg_right _ h4
          linarith
      _ = 8 * (n i ^ 2 + n j ^ 2) * J i j := by ring
  have hnormK : opNorm (dc A K) ≤ ∑ i, 4 * n i ^ 2 * hh i +
      (1 / 2) * ∑ i, ∑ j ∈ (Finset.univ.filter fun j => j ≠ i), 8 * (n i ^ 2 + n j ^ 2) * J i j := by
    rw [hdcK]
    refine le_trans (opN_add _ _) (add_le_add ?_ ?_)
    · exact le_trans (opN_sum _ _) (Finset.sum_le_sum (fun i _ => hb1 i))
    · rw [opN_smul]
      have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
      rw [this]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine le_trans (opN_sum _ _) (Finset.sum_le_sum (fun i _ => ?_))
      exact le_trans (opN_sum _ _) (Finset.sum_le_sum (fun j hj => hb2 i j hj))
  -- step 5: symmetric rearrangement
  have hsymm : ∑ i, ∑ j ∈ (Finset.univ.filter fun j => j ≠ i), n j ^ 2 * J i j =
      ∑ i, ∑ j ∈ (Finset.univ.filter fun j => j ≠ i), n i ^ 2 * J i j := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_pos (Ne.symm hij), if_pos hij]
      simp only [hJ]
      rw [hk2sym]
  have hexp : ∑ i, ∑ j ∈ (Finset.univ.filter fun j => j ≠ i), 8 * (n i ^ 2 + n j ^ 2) * J i j =
      16 * ∑ i, n i ^ 2 * ∑ j ∈ (Finset.univ.filter fun j => j ≠ i), J i j := by
    have e1 : ∀ i, ∑ j ∈ (Finset.univ.filter fun j => j ≠ i), 8 * (n i ^ 2 + n j ^ 2) * J i j =
        8 * ∑ j ∈ (Finset.univ.filter fun j => j ≠ i), n i ^ 2 * J i j +
        8 * ∑ j ∈ (Finset.univ.filter fun j => j ≠ i), n j ^ 2 * J i j := by
      intro i
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_); ring
    rw [Finset.sum_congr rfl (fun i _ => e1 i), Finset.sum_add_distrib]
    have e3 : ∑ i, 8 * ∑ j ∈ (Finset.univ.filter fun j => j ≠ i), n j ^ 2 * J i j =
        ∑ i, 8 * ∑ j ∈ (Finset.univ.filter fun j => j ≠ i), n i ^ 2 * J i j := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, hsymm]
    rw [e3, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.mul_sum]
    ring
  have hfin : (1 / 2) * (∑ i, 4 * n i ^ 2 * hh i +
      (1 / 2) * ∑ i, ∑ j ∈ (Finset.univ.filter fun j => j ≠ i), 8 * (n i ^ 2 + n j ^ 2) * J i j) ≤
      4 * g * ∑ i, n i ^ 2 := by
    rw [hexp]
    have e2 : (1 / 2 : ℝ) * (∑ i, 4 * n i ^ 2 * hh i + (1 / 2) * (16 * ∑ i, n i ^ 2 *
        ∑ j ∈ (Finset.univ.filter fun j => j ≠ i), J i j)) =
        ∑ i, n i ^ 2 * (2 * hh i + 4 * ∑ j ∈ (Finset.univ.filter fun j => j ≠ i), J i j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_); ring
    rw [e2, Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have hgi := hg i
    have hsum0 : 0 ≤ ∑ j ∈ (Finset.univ.filter fun j => j ≠ i), J i j :=
      Finset.sum_nonneg (fun j _ => hJ0 i j)
    have : 2 * hh i + 4 * ∑ j ∈ (Finset.univ.filter fun j => j ≠ i), J i j ≤ 4 * g := by
      have := hh0 i
      simp only [hhh, hJ] at this hsum0 ⊢
      linarith
    have hn2 := sq_nonneg (n i)
    calc n i ^ 2 * (2 * hh i + 4 * ∑ j ∈ (Finset.univ.filter fun j => j ≠ i), J i j)
        ≤ n i ^ 2 * (4 * g) := mul_le_mul_of_nonneg_left this hn2
      _ = 4 * g * n i ^ 2 := by ring
  calc δ * variance A ω ≤ (cip (A *ᵥ ω) (Kt *ᵥ (A *ᵥ ω))).re := hvar
    _ = (1 / 2) * (cip ω (dc A K *ᵥ ω)).re := hstep2
    _ ≤ (1 / 2) * opNorm (dc A K) := by linarith
    _ ≤ (1 / 2) * (∑ i, 4 * n i ^ 2 * hh i +
      (1 / 2) * ∑ i, ∑ j ∈ (Finset.univ.filter fun j => j ≠ i), 8 * (n i ^ 2 + n j ^ 2) * J i j) := by
        linarith
    _ ≤ 4 * g * ∑ i, n i ^ 2 := hfin
