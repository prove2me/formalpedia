-- Prove2me | solution 1 for CollectivityEntanglement.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:00:52.104249+00:00
-- url     : https://prove2.me/submissions/ca3126f6-2e9b-4808-b614-b2eb202fa0b0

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

set_option maxHeartbeats 4000000 in
open A4CL6 A4CL7 A4CL3 in
theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] {dims : ι → ℕ} (e : RefVecs dims)
    (he : e.IsUnit) (L : Finset ι) (Φ : Op dims) (hΦ : Φ.IsHermitian) (z z' : ℕ) (hz : z ≤ L.card)
    (hz' : z' ≤ L.card) (hzz : z ≠ z') (M : ℝ)
    (hM : ∀ i ∈ L, opNorm (Pproj e i * Φ * Qproj e i) ≤ M) :
    opNorm (piEq e L z' * Φ * piEq e L z) ≤
      (Real.sqrt z + Real.sqrt z') * Real.sqrt L.card * M := by
  set W1 := piEq e L z' with hW1
  set W0 := piEq e L z with hW0
  set A := W1 * Φ * W0 with hA
  set N : Op dims := ∑ i ∈ L, Qproj e i with hN
  have hLne : L.Nonempty := by
    rw [← Finset.card_pos]; omega
  obtain ⟨i0, hi0⟩ := hLne
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM i0 hi0)
  set C := (Real.sqrt z + Real.sqrt z') * Real.sqrt L.card * M with hC
  have hC0 : 0 ≤ C := by positivity
  -- the commutator identity
  have hcomm : ((z' : ℂ) - z) • A = ∑ i ∈ L, W1 * (Qproj e i * Φ * Pproj e i - Pproj e i * Φ * Qproj e i) * W0 := by
    have h1 : W1 * N = (z' : ℂ) • W1 := piEq_mul_N e he L z'
    have h2 : N * W0 = (z : ℂ) • W0 := N_mul_piEq e he L z
    have h3 : N * Φ - Φ * N = ∑ i ∈ L, (Qproj e i * Φ * Pproj e i - Pproj e i * Φ * Qproj e i) := by
      rw [hN, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hPQ := P_add_Q e i
      have hP : Pproj e i = 1 - Qproj e i := by rw [← hPQ]; abel
      rw [hP]
      noncomm_ring
    have h4 : W1 * (N * Φ - Φ * N) * W0 = ((z' : ℂ) - z) • A := by
      have e1 : W1 * (N * Φ - Φ * N) * W0 = (W1 * N) * Φ * W0 - W1 * Φ * (N * W0) := by noncomm_ring
      rw [e1, h1, h2, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, sub_smul, hA]
    rw [← h4, h3, Matrix.mul_sum, Finset.sum_mul]
  -- quadratic bounds
  have hQp : ∀ i, IsOrthProj (Qproj e i) := fun i => ⟨Q_herm e i, Q_idem e he i⟩
  have hWp : ∀ w, IsOrthProj (piEq e L w) := fun w => ⟨piEq_herm e L w, piEq_idem e he L w⟩
  have hcontr : ∀ (w : ℕ) (v : Cfg dims → ℂ), vnorm (piEq e L w *ᵥ v) ≤ vnorm v := by
    intro w v
    have hP := hWp w
    have h1 : nsq v = nsq (piEq e L w *ᵥ v) + nsq ((1 - piEq e L w) *ᵥ v) := by
      have hsplit : v = piEq e L w *ᵥ v + (1 - piEq e L w) *ᵥ v := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
      have hcross : cip (piEq e L w *ᵥ v) ((1 - piEq e L w) *ᵥ v) = 0 := by
        rw [cip_mulVec, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP.1.eq, Matrix.mulVec_mulVec,
          Matrix.sub_mul, Matrix.one_mul, hP.2, sub_self, Matrix.zero_mulVec]
        simp [cip]
      have hcross' : cip ((1 - piEq e L w) *ᵥ v) (piEq e L w *ᵥ v) = 0 := by
        rw [cip_swap, hcross, star_zero]
      rw [nsq_eq_re, nsq_eq_re, nsq_eq_re]
      conv_lhs => rw [hsplit]
      rw [cip_add_left', cip_add_right', cip_add_right', hcross, hcross']
      simp
    rw [vnorm_eq_sqrt, vnorm_eq_sqrt]
    apply Real.sqrt_le_sqrt
    linarith [nsq_nonneg ((1 - piEq e L w) *ᵥ v)]
  have hsumQ : ∀ (w : ℕ) (v : Cfg dims → ℂ), w ≤ L.card →
      ∑ i ∈ L, vnorm (Qproj e i *ᵥ (piEq e L w *ᵥ v)) ≤ Real.sqrt L.card * Real.sqrt w * vnorm v := by
    intro w v hw
    set u := piEq e L w *ᵥ v with hu
    have hNu : N *ᵥ u = (w : ℂ) • u := by
      rw [hu, Matrix.mulVec_mulVec, N_mul_piEq e he L w, Matrix.smul_mulVec]
    have hsq : ∑ i ∈ L, vnorm (Qproj e i *ᵥ u) ^ 2 = w * nsq u := by
      have e1 : ∀ i, vnorm (Qproj e i *ᵥ u) ^ 2 = (cip u (Qproj e i *ᵥ u)).re := by
        intro i; rw [vnorm_sq_nsq, cip_proj _ (hQp i)]; simp
      simp only [e1]
      rw [← Complex.re_sum]
      have e2 : ∑ i ∈ L, cip u (Qproj e i *ᵥ u) = cip u (N *ᵥ u) := by
        rw [hN, Matrix.sum_mulVec]
        unfold cip
        simp only [Finset.sum_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
      rw [e2, hNu, cip_smul_right, cip_self]
      simp
    have hCS := Real.sum_mul_le_sqrt_mul_sqrt L (fun _ => (1 : ℝ)) (fun i => vnorm (Qproj e i *ᵥ u))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hCS
    rw [hsq] at hCS
    refine le_trans hCS ?_
    rw [Real.sqrt_mul (Nat.cast_nonneg _), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    rw [← vnorm_eq_sqrt]
    exact hcontr w v
  -- bilinear bound
  have hPQherm : ∀ i, (Qproj e i * Φ * Pproj e i)ᴴ = Pproj e i * Φ * Qproj e i := by
    intro i
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, P_herm, Q_herm, hΦ.eq, Matrix.mul_assoc]
  have hbil : ∀ φ ψ : Cfg dims → ℂ, ‖cip φ (A *ᵥ ψ)‖ ≤ C * vnorm φ * vnorm ψ := by
    intro φ ψ
    have hW1 := hWp z'
    have hW0 := hWp z
    have hai : ∀ i ∈ L, ‖cip φ ((W1 * (Qproj e i * Φ * Pproj e i) * W0) *ᵥ ψ)‖ ≤
        M * vnorm (Qproj e i *ᵥ (W1 *ᵥ φ)) * vnorm ψ := by
      intro i hi
      have hB'Q : Pproj e i * Φ * Qproj e i * Qproj e i = Pproj e i * Φ * Qproj e i := by
        rw [Matrix.mul_assoc, (hQp i).2]
      have e1 : cip φ ((W1 * (Qproj e i * Φ * Pproj e i) * W0) *ᵥ ψ) =
          cip ((Pproj e i * Φ * Qproj e i) *ᵥ (Qproj e i *ᵥ (W1 *ᵥ φ))) (W0 *ᵥ ψ) := by
        calc cip φ ((W1 * (Qproj e i * Φ * Pproj e i) * W0) *ᵥ ψ)
            = cip φ (W1 *ᵥ ((Qproj e i * Φ * Pproj e i) *ᵥ (W0 *ᵥ ψ))) := by
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          _ = cip (W1 *ᵥ φ) ((Qproj e i * Φ * Pproj e i) *ᵥ (W0 *ᵥ ψ)) := by
              rw [cip_mulVec, hW1.1.eq]
          _ = cip ((Pproj e i * Φ * Qproj e i) *ᵥ (W1 *ᵥ φ)) (W0 *ᵥ ψ) := by
              rw [cip_mulVec (W1 *ᵥ φ) (Qproj e i * Φ * Pproj e i), hPQherm i]
          _ = cip ((Pproj e i * Φ * Qproj e i) *ᵥ (Qproj e i *ᵥ (W1 *ᵥ φ))) (W0 *ᵥ ψ) := by
              rw [Matrix.mulVec_mulVec (M := Pproj e i * Φ * Qproj e i) (N := Qproj e i), hB'Q]
      rw [e1]
      refine le_trans (norm_cip_le' _ _) ?_
      have h1 := vnorm_mulVec_le' (Pproj e i * Φ * Qproj e i) (Qproj e i *ᵥ (W1 *ᵥ φ))
      have h2 := hcontr z ψ
      have h3 := hM i hi
      have h4 := vnorm_nonneg' (Qproj e i *ᵥ (W1 *ᵥ φ))
      have h5 := vnorm_nonneg' (W0 *ᵥ ψ)
      have h6 : opNorm (Pproj e i * Φ * Qproj e i) * vnorm (Qproj e i *ᵥ (W1 *ᵥ φ)) ≤
          M * vnorm (Qproj e i *ᵥ (W1 *ᵥ φ)) := mul_le_mul_of_nonneg_right h3 h4
      calc vnorm ((Pproj e i * Φ * Qproj e i) *ᵥ (Qproj e i *ᵥ (W1 *ᵥ φ))) * vnorm (W0 *ᵥ ψ)
          ≤ (M * vnorm (Qproj e i *ᵥ (W1 *ᵥ φ))) * vnorm (W0 *ᵥ ψ) :=
            mul_le_mul_of_nonneg_right (le_trans h1 h6) h5
        _ ≤ (M * vnorm (Qproj e i *ᵥ (W1 *ᵥ φ))) * vnorm ψ :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg hM0 h4)
    have hbi : ∀ i ∈ L, ‖cip φ ((W1 * (Pproj e i * Φ * Qproj e i) * W0) *ᵥ ψ)‖ ≤
        M * vnorm φ * vnorm (Qproj e i *ᵥ (W0 *ᵥ ψ)) := by
      intro i hi
      have hB'Q : Pproj e i * Φ * Qproj e i * Qproj e i = Pproj e i * Φ * Qproj e i := by
        rw [Matrix.mul_assoc, (hQp i).2]
      have e1 : cip φ ((W1 * (Pproj e i * Φ * Qproj e i) * W0) *ᵥ ψ) =
          cip (W1 *ᵥ φ) ((Pproj e i * Φ * Qproj e i) *ᵥ (Qproj e i *ᵥ (W0 *ᵥ ψ))) := by
        calc cip φ ((W1 * (Pproj e i * Φ * Qproj e i) * W0) *ᵥ ψ)
            = cip φ (W1 *ᵥ ((Pproj e i * Φ * Qproj e i) *ᵥ (W0 *ᵥ ψ))) := by
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          _ = cip (W1 *ᵥ φ) ((Pproj e i * Φ * Qproj e i) *ᵥ (W0 *ᵥ ψ)) := by
              rw [cip_mulVec, hW1.1.eq]
          _ = cip (W1 *ᵥ φ) ((Pproj e i * Φ * Qproj e i) *ᵥ (Qproj e i *ᵥ (W0 *ᵥ ψ))) := by
              rw [Matrix.mulVec_mulVec (M := Pproj e i * Φ * Qproj e i) (N := Qproj e i), hB'Q]
      rw [e1]
      refine le_trans (norm_cip_le' _ _) ?_
      have h1 := vnorm_mulVec_le' (Pproj e i * Φ * Qproj e i) (Qproj e i *ᵥ (W0 *ᵥ ψ))
      have h2 := hcontr z' φ
      have h3 := hM i hi
      have h4 := vnorm_nonneg' (Qproj e i *ᵥ (W0 *ᵥ ψ))
      have h5 := vnorm_nonneg' (W1 *ᵥ φ)
      have h6 : opNorm (Pproj e i * Φ * Qproj e i) * vnorm (Qproj e i *ᵥ (W0 *ᵥ ψ)) ≤
          M * vnorm (Qproj e i *ᵥ (W0 *ᵥ ψ)) := mul_le_mul_of_nonneg_right h3 h4
      calc vnorm (W1 *ᵥ φ) * vnorm ((Pproj e i * Φ * Qproj e i) *ᵥ (Qproj e i *ᵥ (W0 *ᵥ ψ)))
          ≤ vnorm (W1 *ᵥ φ) * (M * vnorm (Qproj e i *ᵥ (W0 *ᵥ ψ))) :=
            mul_le_mul_of_nonneg_left (le_trans h1 h6) h5
        _ ≤ vnorm φ * (M * vnorm (Qproj e i *ᵥ (W0 *ᵥ ψ))) :=
            mul_le_mul_of_nonneg_right h2 (mul_nonneg hM0 h4)
        _ = M * vnorm φ * vnorm (Qproj e i *ᵥ (W0 *ᵥ ψ)) := by ring
    -- combine
    have hid : ((z' : ℂ) - z) * cip φ (A *ᵥ ψ) =
        ∑ i ∈ L, (cip φ ((W1 * (Qproj e i * Φ * Pproj e i) * W0) *ᵥ ψ) -
          cip φ ((W1 * (Pproj e i * Φ * Qproj e i) * W0) *ᵥ ψ)) := by
      rw [← cip_smul_right, ← Matrix.smul_mulVec, hcomm, Matrix.sum_mulVec]
      unfold cip
      simp only [Finset.sum_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mulVec]
      simp only [Pi.sub_apply]
      ring
    have hnorm_id : ‖((z' : ℂ) - z) * cip φ (A *ᵥ ψ)‖ ≥ ‖cip φ (A *ᵥ ψ)‖ := by
      rw [norm_mul]
      have : (1 : ℝ) ≤ ‖((z' : ℂ) - z)‖ := by
        rw [show ((z' : ℂ) - z) = (((z' : ℝ) - z : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_eq_abs]
        rcases Nat.lt_or_gt_of_ne hzz with h | h
        · have : (z : ℝ) + 1 ≤ z' := by exact_mod_cast h
          rw [abs_of_pos (by linarith)]; linarith
        · have : (z' : ℝ) + 1 ≤ z := by exact_mod_cast h
          rw [abs_of_neg (by linarith)]; linarith
      nlinarith [norm_nonneg (cip φ (A *ᵥ ψ))]
    have hsum : ‖∑ i ∈ L, (cip φ ((W1 * (Qproj e i * Φ * Pproj e i) * W0) *ᵥ ψ) -
          cip φ ((W1 * (Pproj e i * Φ * Qproj e i) * W0) *ᵥ ψ))‖ ≤
        ∑ i ∈ L, (M * vnorm (Qproj e i *ᵥ (W1 *ᵥ φ)) * vnorm ψ +
          M * vnorm φ * vnorm (Qproj e i *ᵥ (W0 *ᵥ ψ))) := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun i hi => ?_))
      exact le_trans (norm_sub_le _ _) (add_le_add (hai i hi) (hbi i hi))
    have hS1 := hsumQ z' φ hz'
    have hS0 := hsumQ z ψ hz
    have hfinal : ∑ i ∈ L, (M * vnorm (Qproj e i *ᵥ (W1 *ᵥ φ)) * vnorm ψ +
          M * vnorm φ * vnorm (Qproj e i *ᵥ (W0 *ᵥ ψ))) ≤ C * vnorm φ * vnorm ψ := by
      rw [Finset.sum_add_distrib]
      have e1 : ∑ i ∈ L, M * vnorm (Qproj e i *ᵥ (W1 *ᵥ φ)) * vnorm ψ =
          M * vnorm ψ * ∑ i ∈ L, vnorm (Qproj e i *ᵥ (W1 *ᵥ φ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => ?_); ring
      have e2 : ∑ i ∈ L, M * vnorm φ * vnorm (Qproj e i *ᵥ (W0 *ᵥ ψ)) =
          M * vnorm φ * ∑ i ∈ L, vnorm (Qproj e i *ᵥ (W0 *ᵥ ψ)) := by
        rw [Finset.mul_sum]
      rw [e1, e2]
      have hψ0 := vnorm_nonneg' ψ
      have hφ0 := vnorm_nonneg' φ
      have k1 := mul_le_mul_of_nonneg_left hS1 (mul_nonneg hM0 hψ0)
      have k2 := mul_le_mul_of_nonneg_left hS0 (mul_nonneg hM0 hφ0)
      have : C * vnorm φ * vnorm ψ = M * vnorm ψ * (Real.sqrt L.card * Real.sqrt z' * vnorm φ) +
          M * vnorm φ * (Real.sqrt L.card * Real.sqrt z * vnorm ψ) := by rw [hC]; ring
      rw [this]
      linarith
    rw [hid] at hnorm_id
    linarith
  -- operator norm
  show ‖Matrix.toEuclideanCLM (n := Cfg dims) (𝕜 := ℂ) A‖ ≤ C
  refine ContinuousLinearMap.opNorm_le_bound _ hC0 (fun x => ?_)
  have hx : x = WithLp.toLp 2 (WithLp.ofLp x) := rfl
  rw [hx, Matrix.toEuclideanCLM_toLp, ← vnorm_eq_euclid', ← vnorm_eq_euclid']
  set v := WithLp.ofLp x
  have h := hbil (A *ᵥ v) v
  rw [cip_self, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (nsq_nonneg _), ← vnorm_sq_nsq] at h
  have hn := vnorm_nonneg' (A *ᵥ v)
  rcases eq_or_lt_of_le hn with h0 | hpos
  · rw [← h0]; exact mul_nonneg hC0 (vnorm_nonneg' v)
  · have : vnorm (A *ᵥ v) * vnorm (A *ᵥ v) ≤ vnorm (A *ᵥ v) * (C * vnorm v) := by nlinarith
    exact le_of_mul_le_mul_left this hpos
