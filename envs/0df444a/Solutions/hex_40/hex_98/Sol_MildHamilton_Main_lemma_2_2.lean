-- Prove2me | solution 1 for MildHamilton.Main.lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:45:41.485753+00:00
-- url     : https://prove2.me/submissions/22430ea0-e483-4a77-8f19-c5717378b1e4

import Mathlib
import Definitions.hex_69.hex_7e.Def_MildHamilton_Main_Spectral
import Definitions.hex_8b.hex_99.Def_MildHamilton_Main_Assembly
import Definitions.hex_03.hex_19.Def_ExplicitExpanders_Attach_IsNDLambda
import Theorems.hex_2e.hex_08.Thm_MildHamilton_Main_lemma_2_2_norm
open scoped Matrix.Norms.L2Operator
open MildHamilton.Main Matrix

namespace MHx_L22B

theorem norm_euc_sq {ι : Type*} [Fintype ι] (y : ι → ℝ) :
    ‖(WithLp.toLp 2 y : EuclideanSpace ℝ ι)‖ ^ 2 = ∑ i, y i ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp [Real.norm_eq_abs, sq_abs]

theorem opNorm_nonneg' {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) : 0 ≤ opNorm A := norm_nonneg _

theorem opNorm_le_of_sq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (h : ∀ x : n → ℝ, ∑ i, (A *ᵥ x) i ^ 2 ≤ β ^ 2 * ∑ j, x j ^ 2) : opNorm A ≤ β := by
  unfold opNorm
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hβ fun x => ?_
  have h1 : ‖((Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
      LinearMap.toContinuousLinearMap A) x‖ ^ 2 ≤ (β * ‖x‖) ^ 2 := by
    have : ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
      LinearMap.toContinuousLinearMap A) x = WithLp.toLp 2 (A *ᵥ (WithLp.ofLp x)) := rfl
    rw [this, norm_euc_sq, mul_pow]
    have hx : ‖x‖ ^ 2 = ∑ j, (WithLp.ofLp x) j ^ 2 := by
      rw [← norm_euc_sq]
    rw [hx]; exact h _
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1

theorem sq_le_opNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (x : n → ℝ) : ∑ i, (A *ᵥ x) i ^ 2 ≤ opNorm A ^ 2 * ∑ j, x j ^ 2 := by
  have h := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 x)
  have h2 : ‖(EuclideanSpace.equiv m ℝ).symm (A *ᵥ (WithLp.toLp 2 x : EuclideanSpace ℝ n))‖ ^ 2 ≤
      (‖A‖ * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ n)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow] at h2
  have e1 : ‖(EuclideanSpace.equiv m ℝ).symm (A *ᵥ (WithLp.toLp 2 x : EuclideanSpace ℝ n))‖ ^ 2 =
      ∑ i, (A *ᵥ x) i ^ 2 := norm_euc_sq _
  have e2 : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ n)‖ ^ 2 = ∑ j, x j ^ 2 := norm_euc_sq _
  rw [e1, e2] at h2
  exact h2

theorem sum_eq_sum_comp_of_inj {n n' : Type*} [Fintype n] [Fintype n'] (g : n' → n)
    (hg : Function.Injective g) (h : n → ℝ) (hz : ∀ j, (¬ ∃ j', g j' = j) → h j = 0) :
    ∑ j, h j = ∑ j', h (g j') := by
  classical
  have := Finset.sum_map Finset.univ ⟨g, hg⟩ h
  simp only [Function.Embedding.coeFn_mk] at this
  rw [← this]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  apply hz
  rintro ⟨j', rfl⟩
  exact hj (by simp)

theorem opNorm_submatrix_le {m n m' n' : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] [Fintype m'] [Fintype n'] [DecidableEq m'] [DecidableEq n']
    (A : Matrix m n ℝ) (f : m' → m) (g : n' → n) (hf : Function.Injective f)
    (hg : Function.Injective g) : opNorm (A.submatrix f g) ≤ opNorm A := by
  apply opNorm_le_of_sq _ _ (opNorm_nonneg' A)
  intro x
  let x' : n → ℝ := Function.extend g x 0
  have hx' : ∀ j', x' (g j') = x j' := fun j' => hg.extend_apply x 0 j'
  have hx0 : ∀ j, (¬ ∃ j', g j' = j) → x' j = 0 := fun j hj => by
    simp only [x', Function.extend_apply' _ _ _ hj, Pi.zero_apply]
  have hmul : ∀ i', (A.submatrix f g *ᵥ x) i' = (A *ᵥ x') (f i') := by
    intro i'
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    rw [sum_eq_sum_comp_of_inj g hg (fun j => A (f i') j * x' j)
      (fun j hj => by simp [hx0 j hj])]
    simp only [hx']
  have hsq : ∑ j, x' j ^ 2 = ∑ j', x j' ^ 2 := by
    rw [sum_eq_sum_comp_of_inj g hg (fun j => x' j ^ 2) (fun j hj => by simp [hx0 j hj])]
    simp only [hx']
  calc ∑ i', (A.submatrix f g *ᵥ x) i' ^ 2 = ∑ i', (A *ᵥ x') (f i') ^ 2 := by simp only [hmul]
    _ = ∑ i ∈ Finset.univ.map ⟨f, hf⟩, (A *ᵥ x') i ^ 2 := by rw [Finset.sum_map]; rfl
    _ ≤ ∑ i, (A *ᵥ x') i ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ opNorm A ^ 2 * ∑ j, x' j ^ 2 := sq_le_opNorm A x'
    _ = opNorm A ^ 2 * ∑ j', x j' ^ 2 := by rw [hsq]

theorem opNorm_transpose {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) : opNorm Aᵀ = opNorm A := by
  unfold opNorm
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.l2_opNorm_conjTranspose A

open scoped RealInnerProductSpace in
theorem opNorm_le_of_eig {V : Type*} [Fintype V] [DecidableEq V] (B : Matrix V V ℝ)
    (hB : B.IsHermitian) (β : ℝ) (hβ : 0 ≤ β) (h : ∀ k, |hB.eigenvalues k| ≤ β) :
    opNorm B ≤ β := by
  apply opNorm_le_of_sq _ _ hβ
  intro x
  set b := hB.eigenvectorBasis
  have hBT : Bᵀ = B := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hB.eq
  have key : ∀ k, ⟪b k, (WithLp.toLp 2 (B *ᵥ x) : EuclideanSpace ℝ V)⟫ =
      hB.eigenvalues k * ⟪b k, (WithLp.toLp 2 x : EuclideanSpace ℝ V)⟫ := by
    intro k
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hBT,
      hB.mulVec_eigenvectorBasis, smul_dotProduct, smul_eq_mul, dotProduct_comm]
  have e1 : ∑ i, (B *ᵥ x) i ^ 2 = ∑ k, ⟪b k, (WithLp.toLp 2 (B *ᵥ x) : EuclideanSpace ℝ V)⟫ ^ 2 := by
    rw [b.sum_sq_inner_right, norm_euc_sq]
  have e2 : ∑ j, x j ^ 2 = ∑ k, ⟪b k, (WithLp.toLp 2 x : EuclideanSpace ℝ V)⟫ ^ 2 := by
    rw [b.sum_sq_inner_right, norm_euc_sq]
  rw [e1, e2, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [key, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have := h k
  nlinarith [abs_nonneg (hB.eigenvalues k), sq_abs (hB.eigenvalues k)]

open Classical in
noncomputable def Bm {V : Type*} (G : SimpleGraph V) (c : ℝ) : Matrix V V ℝ :=
  fun u w => (if G.Adj u w then 1 else 0) - c

theorem Bm_apply' {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ)
    (u w : V) : Bm G c u w = G.adjMatrix ℝ u w - c := by
  unfold Bm
  rw [SimpleGraph.adjMatrix_apply]
  by_cases h : G.Adj u w <;> simp [h]

theorem centered_eq {V : Type*} (G : SimpleGraph V) (c : ℝ) (U W : Finset V) :
    centeredBiadj G c U W = (Bm G c).submatrix (fun u : U => (u : V)) (fun w : W => (w : V)) := rfl

theorem Bm_herm {V : Type*} (G : SimpleGraph V) (c : ℝ) : (Bm G c).IsHermitian := by
  ext u w
  simp only [Matrix.conjTranspose_apply, star_trivial, Bm]
  rw [G.adj_comm]

theorem adj01 {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u w : V) :
    G.adjMatrix ℝ u w = 0 ∨ G.adjMatrix ℝ u w = 1 := by
  rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> simp

theorem row_sum {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n d : ℕ) (lam : ℝ) (hG : ExplicitExpanders.Attach.IsNDLambda G n d lam) (u : V) :
    ∑ w, G.adjMatrix ℝ u w = d := by
  have := congrFun hG.2.2.2.1 u
  simpa [Matrix.mulVec, dotProduct] using this

theorem Bm_row_sq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n d : ℕ) (lam : ℝ) (hG : ExplicitExpanders.Attach.IsNDLambda G n d lam) (hn : 0 < n) (u : V) :
    ∑ w, Bm G ((d : ℝ) / n) u w ^ 2 ≤ d := by
  have hcard : (Fintype.card V : ℝ) = n := by exact_mod_cast hG.2.1
  have e : ∀ w, Bm G ((d : ℝ) / n) u w ^ 2 =
      (1 - 2 * ((d : ℝ) / n)) * G.adjMatrix ℝ u w + ((d : ℝ) / n) ^ 2 := by
    intro w
    rw [Bm_apply']
    rcases adj01 G u w with h | h <;> rw [h] <;> ring
  simp only [e]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, row_sum G n d lam hG u, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, hcard]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : (n : ℝ) * ((d : ℝ) / n) ^ 2 = d * ((d : ℝ) / n) := by field_simp
  rw [this]
  have : 0 ≤ (d : ℝ) * ((d : ℝ) / n) := by positivity
  nlinarith

theorem Bm_mulVec_one {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (n d : ℕ) (lam : ℝ) (hG : ExplicitExpanders.Attach.IsNDLambda G n d lam)
    (hn : 0 < n) : Bm G ((d : ℝ) / n) *ᵥ (fun _ => (1 : ℝ)) = 0 := by
  have hcard : (Fintype.card V : ℝ) = n := by exact_mod_cast hG.2.1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  funext u
  simp only [Matrix.mulVec, dotProduct, mul_one, Bm_apply', Finset.sum_sub_distrib,
    row_sum G n d lam hG u, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, Pi.zero_apply]
  field_simp
  ring

theorem Bm_opNorm {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (n d : ℕ) (lam β : ℝ) (hG : ExplicitExpanders.Attach.IsNDLambda G n d lam)
    (hn : 0 < n) (hβ : 0 ≤ β) (hlam : lam ≤ β) : opNorm (Bm G ((d : ℝ) / n)) ≤ β := by
  set c : ℝ := (d : ℝ) / n
  have hB := Bm_herm G c
  apply opNorm_le_of_eig _ hB β hβ
  intro k
  set v : V → ℝ := ⇑(hB.eigenvectorBasis k)
  set μ := hB.eigenvalues k
  have hv : Bm G c *ᵥ v = μ • v := hB.mulVec_eigenvectorBasis k
  have hv0 : v ≠ 0 := by
    intro h0
    have h1 : ‖hB.eigenvectorBasis k‖ = 1 := (hB.eigenvectorBasis).orthonormal.1 k
    have h2 : hB.eigenvectorBasis k = 0 := by
      ext i; exact congrFun h0 i
    rw [h2, norm_zero] at h1; exact zero_ne_one h1
  have hBT : (Bm G c)ᵀ = Bm G c := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hB.eq
  have hsum : μ * ∑ i, v i = 0 := by
    have : (fun _ => (1 : ℝ)) ⬝ᵥ (Bm G c *ᵥ v) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hBT, Bm_mulVec_one G n d lam hG hn,
        zero_dotProduct]
    rw [hv] at this
    simpa [dotProduct, Finset.mul_sum] using this
  rcases mul_eq_zero.1 hsum with h | h
  · rw [h, abs_zero]; exact hβ
  · have hA : G.adjMatrix ℝ *ᵥ v = μ • v := by
      rw [← hv]
      funext i
      simp only [Matrix.mulVec, dotProduct, Bm_apply', sub_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum, h, mul_zero, sub_zero]
    exact le_trans (hG.2.2.2.2 μ v hv0 h hA) hlam


theorem quad_eq {U W : Type*} [Fintype U] [Fintype W] (K : Matrix U W ℝ) (x : W → ℝ) :
    ∑ i, (K *ᵥ x) i ^ 2 = x ⬝ᵥ ((Kᴴ * K) *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mulVec_transpose,
    dotProduct_comm, ← Matrix.dotProduct_mulVec]
  simp [dotProduct, sq]

theorem s2_le {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (K L : Matrix U W ℝ) (hKL : ∀ x : W → ℝ, ∑ j, x j = 0 → K *ᵥ x = L *ᵥ x) :
    secondSingularValue K ≤ opNorm L := by
  unfold secondSingularValue
  split_ifs with h
  swap
  · exact opNorm_nonneg' L
  set hM := Matrix.isHermitian_conjTranspose_mul_self K
  set M := Kᴴ * K
  let e : Fin (Fintype.card W) ≃ W := Fintype.equivOfCardEq (Fintype.card_fin _)
  have hev : ∀ k, hM.eigenvalues (e k) = hM.eigenvalues₀ k := by
    intro k
    simp [Matrix.IsHermitian.eigenvalues, e]
  let i0 := e ⟨0, by omega⟩
  let i1 := e ⟨1, h⟩
  have hi : i0 ≠ i1 := by
    intro h'
    have := e.injective h'
    simp at this
  have hl : hM.eigenvalues i1 ≤ hM.eigenvalues i0 := by
    rw [hev, hev]; exact hM.eigenvalues₀_antitone (by simp [Fin.le_def])
  set b := hM.eigenvectorBasis
  set v0 : W → ℝ := ⇑(b i0)
  set v1 : W → ℝ := ⇑(b i1)
  have hdot : ∀ i j, (⇑(b i) : W → ℝ) ⬝ᵥ ⇑(b j) = if i = j then 1 else 0 := by
    intro i j
    have := orthonormal_iff_ite.1 b.orthonormal j i
    rw [EuclideanSpace.inner_eq_star_dotProduct] at this
    simpa [star_trivial, eq_comm] using this
  have h00 : v0 ⬝ᵥ v0 = 1 := by rw [hdot]; simp
  have h11 : v1 ⬝ᵥ v1 = 1 := by rw [hdot]; simp
  have h01 : v0 ⬝ᵥ v1 = 0 := by rw [hdot]; simp [hi]
  have h10 : v1 ⬝ᵥ v0 = 0 := by rw [hdot]; simp [hi.symm]
  have hM0 : M *ᵥ v0 = hM.eigenvalues i0 • v0 := hM.mulVec_eigenvectorBasis i0
  have hM1 : M *ᵥ v1 = hM.eigenvalues i1 • v1 := hM.mulVec_eigenvectorBasis i1
  -- a test vector in span(v0, v1) orthogonal to 1
  have hx : ∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧ ∑ j, (α • v0 + β • v1) j = 0 := by
    by_cases hs : ∑ j, v0 j = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hs]⟩
    · refine ⟨∑ j, v1 j, -∑ j, v0 j, Or.inr (neg_ne_zero.2 hs), ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      ring
  obtain ⟨α, β, hne, hsum⟩ := hx
  set x := α • v0 + β • v1
  have hxx : x ⬝ᵥ x = α ^ 2 + β ^ 2 := by
    simp only [x, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      h00, h11, h01, h10]
    ring
  have hxMx : x ⬝ᵥ (M *ᵥ x) = α ^ 2 * hM.eigenvalues i0 + β ^ 2 * hM.eigenvalues i1 := by
    simp only [x, Matrix.mulVec_add, Matrix.mulVec_smul, hM0, hM1, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, h00, h11, h01, h10]
    ring
  have hpos : 0 < α ^ 2 + β ^ 2 := by
    rcases hne with h' | h'
    · have := pow_pos (abs_pos.2 h') 2; rw [sq_abs] at this; nlinarith [sq_nonneg β]
    · have := pow_pos (abs_pos.2 h') 2; rw [sq_abs] at this; nlinarith [sq_nonneg α]
  have h1 : hM.eigenvalues i1 * (α ^ 2 + β ^ 2) ≤ ∑ i, (K *ᵥ x) i ^ 2 := by
    rw [quad_eq, hxMx]
    have := mul_le_mul_of_nonneg_left hl (sq_nonneg α)
    nlinarith
  have h2 : ∑ i, (K *ᵥ x) i ^ 2 ≤ opNorm L ^ 2 * (α ^ 2 + β ^ 2) := by
    rw [hKL x hsum, ← hxx]
    have := sq_le_opNorm L x
    simpa [dotProduct, sq] using this
  have h3 : hM.eigenvalues₀ ⟨1, h⟩ ≤ opNorm L ^ 2 := by
    rw [← hev]
    exact le_of_mul_le_mul_right (le_trans h1 h2) hpos
  calc Real.sqrt (hM.eigenvalues₀ ⟨1, h⟩) ≤ Real.sqrt (opNorm L ^ 2) := Real.sqrt_le_sqrt h3
    _ = opNorm L := Real.sqrt_sq (opNorm_nonneg' L)

theorem biadj_centered {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : ℝ) (U W : Finset V) (x : W → ℝ) (hx : ∑ j, x j = 0) :
    biadjacency G U W *ᵥ x = centeredBiadj G c U W *ᵥ x := by
  funext u
  have e : ∀ w : W, centeredBiadj G c U W u w = biadjacency G U W u w - c := by
    intro w
    simp only [centeredBiadj, biadjacency, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply]
    by_cases h : G.Adj (u : V) (w : V) <;> simp [h]
  simp only [Matrix.mulVec, dotProduct, e, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hx,
    mul_zero, sub_zero]

end MHx_L22B

open Classical in
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n d m : ℕ) (lam δ a : ℝ) (ha : 0 < a) (hG : ExplicitExpanders.Attach.IsNDLambda G n d lam) (hδ : 0 < δ)
    (hlam : lam ≤ (1 - δ) * d) (hm : 2 ≤ m) (hp : (m : ℝ) / n ≤ δ / 100)
    (hD : 30000 * (a + 4) * δ ^ (-2 : ℤ) * Real.log n ≤ (m : ℝ) / n * d) :
    UniformProbGE
      (((Finset.powersetCard m (Finset.univ : Finset V)) ×ˢ
        (Finset.powersetCard m (Finset.univ : Finset V))).filter fun UW => Disjoint UW.1 UW.2)
      (fun UW => secondSingularValue (biadjacency G UW.1 UW.2) ≤ (1 - δ / 2) * ((m : ℝ) / n * d))
      (1 - (n : ℝ) ^ (-a)) := by
  by_cases hδ1 : δ < 1
  · have N := lemma_2_2_norm G n d m lam δ a ha hG hδ hδ1 hlam hm hp hD
    unfold UniformProbGE at N ⊢
    refine le_trans N ?_
    norm_cast
    apply Finset.card_le_card
    apply Finset.monotone_filter_right
    intro UW _ hUW
    exact le_trans (MHx_L22B.s2_le _ _ (MHx_L22B.biadj_centered G ((d : ℝ) / n) UW.1 UW.2)) hUW
  · push Not at hδ1
    have hcardV : Fintype.card V = n := hG.2.1
    unfold UniformProbGE
    by_cases h2m : 2 * m ≤ n
    swap
    · have hS : ((Finset.powersetCard m (Finset.univ : Finset V) ×ˢ
          Finset.powersetCard m (Finset.univ : Finset V)).filter
            fun UW : Finset V × Finset V => Disjoint UW.1 UW.2) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        rintro ⟨U, W⟩ hUW
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard] at hUW
        have h1 := Finset.card_union_of_disjoint hUW.2
        have h2 := Finset.card_le_univ (U ∪ W)
        omega
      rw [hS]; simp
    exfalso
    have hn : 0 < n := by omega
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hlam0 : lam ≤ 0 := by
      have : (1 - δ) * (d : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
      linarith
    have hB := MHx_L22B.Bm_opNorm G n d lam 0 hG hn le_rfl hlam0
    have hB0 : MHx_L22B.Bm G ((d : ℝ) / n) = 0 := by
      have : opNorm (MHx_L22B.Bm G ((d : ℝ) / n)) = 0 :=
        le_antisymm hB (MHx_L22B.opNorm_nonneg' _)
      exact norm_eq_zero.1 this
    obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    have hvv := congrFun (congrFun hB0 v) v
    simp only [MHx_L22B.Bm, G.loopless.irrefl v, if_false, Matrix.zero_apply, zero_sub,
      neg_eq_zero] at hvv
    have hd0 : (d : ℝ) = 0 := by
      rcases div_eq_zero_iff.1 hvv with h | h
      · exact h
      · exact absurd h hnR.ne'
    rw [hd0, mul_zero] at hD
    have hN2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
    have : 0 < 30000 * (a + 4) * δ ^ (-2 : ℤ) * Real.log n := by positivity
    linarith
