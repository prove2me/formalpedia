-- Prove2me | solution 1 for MildHamilton.Main.lemma_2_2_norm
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:29:38.875173+00:00
-- url     : https://prove2.me/submissions/5cab0501-1d38-4453-876b-d14216c46e34

import Mathlib
import Definitions.hex_69.hex_7e.Def_MildHamilton_Main_Spectral
import Theorems.hex_4d.hex_dd.Thm_MildHamilton_Main_lemma_2_4
import Theorems.hex_01.hex_92.Thm_MildHamilton_Main_hypergeom_tails
import Definitions.hex_8b.hex_99.Def_MildHamilton_Main_Assembly
import Definitions.hex_03.hex_19.Def_ExplicitExpanders_Attach_IsNDLambda

open scoped Matrix.Norms.L2Operator
open MildHamilton.Main Matrix

namespace MHx_L22N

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

theorem sample_cols {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (F : Matrix ι κ ℝ) (k : ℕ) (hι : 1 ≤ Fintype.card ι) (hκ : 1 ≤ Fintype.card κ)
    (hk : k ≤ Fintype.card κ) (c : ℝ) (hc : ∀ j, Real.sqrt (∑ i, F i j ^ 2) ≤ c) (t : ℝ) (ht : 0 < t)
    (P : Finset κ → Prop) [DecidablePred P]
    (hP : ∀ I, P I → Real.sqrt ((k : ℝ) / Fintype.card κ) * opNorm F + c * Real.sqrt t <
        opNorm (F.submatrix id fun j : I => (j : κ))) :
    (((Finset.powersetCard k (Finset.univ : Finset κ)).filter P).card : ℝ) ≤
      (Fintype.card ι : ℝ) * ((Fintype.card κ : ℝ) + 1) * Real.exp (-t) *
        ((Fintype.card κ).choose k : ℝ) := by
  classical
  set r := Fintype.card ι with hr
  set s := Fintype.card κ with hs
  let e₁ : ι ≃ Fin r := Fintype.equivFin ι
  let e₂ : κ ≃ Fin s := Fintype.equivFin κ
  let F' : Matrix (Fin r) (Fin s) ℝ := F.submatrix e₁.symm e₂.symm
  let f : Fin s → ℝ := fun j => Real.sqrt (∑ i, F' i j ^ 2)
  have : Nonempty (Fin s) := ⟨⟨0, by omega⟩⟩
  obtain ⟨j₀, hj₀⟩ := Finite.exists_max f
  have hc₀ : IsGreatest (Set.range f) (f j₀) := ⟨⟨j₀, rfl⟩, by rintro _ ⟨j, rfl⟩; exact hj₀ j⟩
  have hfc : f j₀ ≤ c := by
    have : f j₀ = Real.sqrt (∑ i, F i (e₂.symm j₀) ^ 2) := by
      simp only [f, F', Matrix.submatrix_apply]
      congr 1
      exact Equiv.sum_comp e₁.symm (fun i => F i (e₂.symm j₀) ^ 2)
    rw [this]; exact hc _
  have L := lemma_2_4 (r := r) (s := s) (k := k) hι hκ hk F' (f j₀) hc₀ t ht
  unfold UniformProbLE at L
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at L
  refine le_trans ?_ L
  norm_cast
  apply Finset.card_le_card_of_injOn (fun I => I.map e₂.toEmbedding)
  · intro I hI
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hI ⊢
    refine ⟨⟨Finset.subset_univ _, by rw [Finset.card_map]; exact hI.1.2⟩, ?_⟩
    have hb := hP I hI.2
    have h1 : opNorm F' ≤ opNorm F :=
      opNorm_submatrix_le F e₁.symm e₂.symm e₁.symm.injective e₂.symm.injective
    let ψ : I → (I.map e₂.toEmbedding) := fun j => ⟨e₂ j, Finset.mem_map_of_mem _ j.2⟩
    have hψ : Function.Injective ψ := by
      intro a b hab
      apply Subtype.ext
      have := congrArg Subtype.val hab
      exact e₂.injective this
    have heq : F.submatrix id (fun j : I => (j : κ)) =
        (F'.submatrix id (fun j : (I.map e₂.toEmbedding) => (j : Fin s))).submatrix e₁ ψ := by
      ext i j
      simp [F', ψ]
    have h2 : opNorm (F.submatrix id (fun j : I => (j : κ))) ≤
        opNorm (F'.submatrix id (fun j : (I.map e₂.toEmbedding) => (j : Fin s))) := by
      rw [heq]; exact opNorm_submatrix_le _ _ _ e₁.injective hψ
    have h3 : f j₀ * Real.sqrt t ≤ c * Real.sqrt t :=
      mul_le_mul_of_nonneg_right hfc (Real.sqrt_nonneg _)
    have h4 : Real.sqrt ((k : ℝ) / s) * opNorm F' ≤ Real.sqrt ((k : ℝ) / s) * opNorm F :=
      mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
    linarith
  · intro I _ J _ hIJ
    exact Finset.map_injective _ hIJ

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

theorem Bm_col_sq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : ℝ) (hc : 0 ≤ c) (U : Finset V) (j : V) :
    ∑ u : U, Bm G c u j ^ 2 ≤ ((U ∩ G.neighborFinset j).card : ℝ) + U.card * c ^ 2 := by
  have e : ∀ u, Bm G c u j ^ 2 = (1 - 2 * c) * G.adjMatrix ℝ u j + c ^ 2 := by
    intro u
    rw [Bm_apply']
    rcases adj01 G u j with h | h <;> rw [h] <;> ring
  rw [Finset.sum_coe_sort U (fun u => Bm G c u j ^ 2)]
  simp only [e]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have hs : ∑ u ∈ U, G.adjMatrix ℝ u j = ((U ∩ G.neighborFinset j).card : ℝ) := by
    simp only [SimpleGraph.adjMatrix_apply]
    rw [Finset.sum_boole]
    congr 2
    ext u
    simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
  rw [hs]
  have : 0 ≤ ((U ∩ G.neighborFinset j).card : ℝ) := Nat.cast_nonneg _
  nlinarith

theorem card_filter_prod {α β : Type*} (s : Finset α) (t : Finset β) (R : α × β → Prop)
    [DecidablePred R] :
    ((s ×ˢ t).filter R).card = ∑ a ∈ s, (t.filter fun b => R (a, b)).card := by
  rw [Finset.card_filter, Finset.sum_product]
  simp only [Finset.card_filter]

theorem card_disj (V : Type*) [Fintype V] [DecidableEq V] (m : ℕ) (U : Finset V)
    (hU : U.card = m) (Q : Finset V → Prop) [DecidablePred Q] (hQ : ∀ W, Q W → Disjoint U W) :
    (((Finset.powersetCard m (Finset.univ : Finset V)).filter Q).card : ℝ) ≤
      ((Fintype.card V - m).choose m : ℕ) := by
  have : (Finset.powersetCard m (Finset.univ : Finset V)).filter Q ⊆ Finset.powersetCard m Uᶜ := by
    intro W hW
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hW
    rw [Finset.mem_powersetCard, Finset.subset_compl_iff_disjoint_left]
    exact ⟨hQ W hW.2, hW.1.2⟩
  have h2 := Finset.card_le_card this
  rw [Finset.card_powersetCard, Finset.card_compl, hU] at h2
  exact_mod_cast h2

theorem card_disj_eq (V : Type*) [Fintype V] [DecidableEq V] (m : ℕ) (U : Finset V)
    (hU : U.card = m) :
    ((Finset.powersetCard m (Finset.univ : Finset V)).filter fun W => Disjoint U W).card =
      (Fintype.card V - m).choose m := by
  have : (Finset.powersetCard m (Finset.univ : Finset V)).filter (fun W => Disjoint U W) =
      Finset.powersetCard m Uᶜ := by
    ext W
    rw [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_powersetCard,
      Finset.subset_compl_iff_disjoint_left]
    simp [and_comm]
  rw [this, Finset.card_powersetCard, Finset.card_compl, hU]

theorem rowBad_count {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (n d m : ℕ) (lam : ℝ) (hG : ExplicitExpanders.Attach.IsNDLambda G n d lam)
    (hn : 0 < n) (hmn : m ≤ n) (t : ℝ) (ht : 0 < t) (Q : Finset V → Prop) [DecidablePred Q]
    (hQ : ∀ U, Q U → Real.sqrt ((m : ℝ) / n) * opNorm (Bm G ((d : ℝ) / n)) + Real.sqrt d * Real.sqrt t <
      opNorm ((Bm G ((d : ℝ) / n)).submatrix (fun u : U => (u : V)) id)) :
    (((Finset.powersetCard m (Finset.univ : Finset V)).filter Q).card : ℝ) ≤
      (n : ℝ) * ((n : ℝ) + 1) * Real.exp (-t) * (n.choose m : ℝ) := by
  have hcard : Fintype.card V = n := hG.2.1
  have L := sample_cols (Bm G ((d : ℝ) / n))ᵀ m (by omega) (by omega) (by omega) (Real.sqrt d)
    (fun j => by
      apply Real.sqrt_le_sqrt
      simpa [Matrix.transpose_apply] using Bm_row_sq G n d lam hG hn j) t ht Q
    (fun U hU => by
      have h1 := hQ U hU
      rw [opNorm_transpose, hcard]
      have : (Bm G ((d : ℝ) / n))ᵀ.submatrix id (fun j : U => (j : V)) =
          ((Bm G ((d : ℝ) / n)).submatrix (fun u : U => (u : V)) id)ᵀ := by
        rw [Matrix.transpose_submatrix]
      rw [this, opNorm_transpose]
      exact h1)
  rw [hcard] at L
  exact L

theorem colBad_count {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (n d m : ℕ) (lam : ℝ) (hG : ExplicitExpanders.Attach.IsNDLambda G n d lam)
    (hmn : m ≤ n) (Q : Finset V → Prop) [DecidablePred Q]
    (hQ : ∀ U, Q U → ∃ j, 2 * ((m : ℝ) / n * d) ≤ ((U ∩ G.neighborFinset j).card : ℝ)) :
    (((Finset.powersetCard m (Finset.univ : Finset V)).filter Q).card : ℝ) ≤
      (n : ℝ) * Real.exp (-(((m : ℝ) / n * d) / 3)) * (n.choose m : ℝ) := by
  classical
  have hcard : Fintype.card V = n := hG.2.1
  set P := Finset.powersetCard m (Finset.univ : Finset V)
  have hsub : P.filter Q ⊆ Finset.univ.biUnion (fun j : V => P.filter fun U =>
      2 * ((m : ℝ) / n * d) ≤ ((U ∩ G.neighborFinset j).card : ℝ)) := by
    intro U hU
    rw [Finset.mem_filter] at hU
    obtain ⟨j, hj⟩ := hQ U hU.2
    rw [Finset.mem_biUnion]
    exact ⟨j, Finset.mem_univ _, Finset.mem_filter.2 ⟨hU.1, hj⟩⟩
  have h1 := le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have h2 : ∀ j : V, (((P.filter fun U =>
      2 * ((m : ℝ) / n * d) ≤ ((U ∩ G.neighborFinset j).card : ℝ)).card : ℕ) : ℝ) ≤
      Real.exp (-(((m : ℝ) / n * d) / 3)) * (n.choose m : ℝ) := by
    intro j
    have H := (hypergeom_tails (G.neighborFinset j) m (by omega)).1 1 zero_le_one le_rfl
    unfold UniformProbLE at H
    have hdeg : (G.neighborFinset j).card = d := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hG.1 j
    rw [hdeg, hcard] at H
    rw [Finset.card_powersetCard, Finset.card_univ, hcard] at H
    have e1 : (1 + 1) * ((d : ℝ) * m / n) = 2 * ((m : ℝ) / n * d) := by ring
    have e2 : -((1 : ℝ) ^ 2 * ((d : ℝ) * m / n) / 3) = -(((m : ℝ) / n * d) / 3) := by ring
    rw [e1, e2] at H
    refine le_trans ?_ H
    exact_mod_cast le_rfl
  have h3 : ((P.filter Q).card : ℝ) ≤ ∑ j : V, (((P.filter fun U =>
      2 * ((m : ℝ) / n * d) ≤ ((U ∩ G.neighborFinset j).card : ℝ)).card : ℕ) : ℝ) := by
    exact_mod_cast h1
  refine le_trans h3 (le_trans (Finset.sum_le_sum fun j _ => h2 j) ?_)
  rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  ring_nf; exact le_rfl


theorem le_of_sq_le' {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]

theorem alg0 (n m d δ t β Y Z p D q s1 s2 s3 s4 : ℝ) (hm : 0 < m) (hmn : 2 * m ≤ n) (hd : 0 ≤ d)
    (hδ : 0 < δ) (hpn : p = m / n) (hDp : D = p * d) (hp : p ≤ δ / 100) (ht : 0 < t)
    (hD : 30000 * t ≤ δ ^ 2 * D)
    (hβ : β ≤ (1 - δ) * d) (hβ0 : 0 ≤ β)
    (hq0 : 0 ≤ q) (hq2 : q ^ 2 = m / (n - m)) (hs10 : 0 ≤ s1) (hs1 : s1 ^ 2 = p)
    (hs20 : 0 ≤ s2) (hs2 : s2 ^ 2 = d) (hs30 : 0 ≤ s3) (hs3 : s3 ^ 2 = t)
    (hs40 : 0 ≤ s4) (hs4 : s4 ^ 2 = 3 * D)
    (hY : Y ≤ s1 * β + s2 * s3) (hZ : Z ≤ q * Y + s4 * s3) :
    Z ≤ (1 - δ / 2) * D := by
  have hn : 0 < n := by linarith
  have hnm : 0 < n - m := by linarith
  have hp0 : 0 < p := by rw [hpn]; exact div_pos hm hn
  have hD0 : 0 ≤ D := by rw [hDp]; exact mul_nonneg hp0.le hd
  have hm_n : m / (n - m) ≤ p * (1 + p) ^ 2 := by
    rw [hpn, div_le_iff₀ hnm]
    have : m / n * (1 + m / n) ^ 2 * (n - m) = m * ((n + m) ^ 2 * (n - m)) / n ^ 3 := by
      field_simp
    rw [this, le_div_iff₀ (by positivity)]
    have h0 : 0 ≤ n ^ 2 - n * m - m ^ 2 := by
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ n - 2 * m) (by linarith : (0:ℝ) ≤ n + m), sq_nonneg m]
    have : n ^ 3 ≤ (n + m) ^ 2 * (n - m) := by linarith [mul_nonneg hm.le h0]
    linarith [mul_le_mul_of_nonneg_left this hm.le]
  have ha1 : q * s1 ≤ p * (1 + p) := by
    apply le_of_sq_le' (by positivity)
    rw [mul_pow, hq2, hs1]
    linarith [mul_le_mul_of_nonneg_left hm_n hp0.le]
  have hZ1 : Z ≤ q * s1 * β + q * s2 * s3 + s4 * s3 := by
    linarith [mul_le_mul_of_nonneg_left hY hq0]
  have hT1 : q * s1 * β ≤ (1 - δ) * D + δ / 100 * D := by
    have h0 : 0 ≤ p * (1 + p) := by positivity
    have h1 : q * s1 * β ≤ p * (1 + p) * ((1 - δ) * d) :=
      mul_le_mul ha1 hβ hβ0 h0
    have h2 : p * (1 + p) * ((1 - δ) * d) = (1 + p) * (1 - δ) * D := by rw [hDp]; ring
    have h3 : (1 + p) * (1 - δ) * D ≤ (1 - δ) * D + p * D := by
      linarith [mul_nonneg (mul_nonneg hp0.le hδ.le) hD0]
    have h4 : p * D ≤ δ / 100 * D := mul_le_mul_of_nonneg_right hp hD0
    linarith
  have e3 : 30000 * (D * t) ≤ δ ^ 2 * D * D := by
    linarith [mul_le_mul_of_nonneg_left hD hD0]
  have hT2 : q * s2 * s3 ≤ δ / 100 * D := by
    apply le_of_sq_le' (by positivity)
    rw [mul_pow, mul_pow, hq2, hs2, hs3]
    have e1 : m / (n - m) ≤ 2 * p := by
      rw [hpn, div_le_iff₀ hnm]
      have : 2 * (m / n) * (n - m) = m * (2 * (n - m)) / n := by field_simp
      rw [this, le_div_iff₀ hn]
      linarith [mul_nonneg hm.le (by linarith : (0:ℝ) ≤ n - 2 * m)]
    have e2 : m / (n - m) * d * t ≤ 2 * D * t := by
      have h5 := mul_le_mul_of_nonneg_right e1 hd
      have h6 := mul_le_mul_of_nonneg_right h5 ht.le
      rw [hDp]; linarith
    linarith [sq_nonneg (δ * D)]
  have hT3 : s4 * s3 ≤ δ / 100 * D := by
    apply le_of_sq_le' (by positivity)
    rw [mul_pow, hs4, hs3]
    linarith
  have : Z ≤ (1 - δ) * D + 3 * (δ / 100 * D) := by linarith
  linarith [mul_nonneg hδ.le hD0]

theorem alg (n m d δ t β Y Z : ℝ) (hm : 0 < m) (hmn : 2 * m ≤ n) (hd : 0 ≤ d) (hδ : 0 < δ)
    (hp : m / n ≤ δ / 100) (ht : 0 < t) (hD : 30000 * t ≤ δ ^ 2 * (m / n * d))
    (hβ : β ≤ (1 - δ) * d) (hβ0 : 0 ≤ β)
    (hY : Y ≤ Real.sqrt (m / n) * β + Real.sqrt d * Real.sqrt t)
    (hZ : Z ≤ Real.sqrt (m / (n - m)) * Y + Real.sqrt (3 * (m / n * d)) * Real.sqrt t) :
    Z ≤ (1 - δ / 2) * (m / n * d) := by
  have hn : 0 < n := by linarith
  have hnm : 0 < n - m := by linarith
  exact alg0 n m d δ t β Y Z (m / n) (m / n * d) _ _ _ _ _ hm hmn hd hδ rfl rfl hp ht hD hβ hβ0
    (Real.sqrt_nonneg _) (Real.sq_sqrt (div_nonneg hm.le hnm.le)) (Real.sqrt_nonneg _)
    (Real.sq_sqrt (div_nonneg hm.le hn.le)) (Real.sqrt_nonneg _) (Real.sq_sqrt hd)
    (Real.sqrt_nonneg _) (Real.sq_sqrt ht.le) (Real.sqrt_nonneg _)
    (Real.sq_sqrt (by positivity)) hY hZ

theorem goodU_bound {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (n d m : ℕ) (lam δ t : ℝ) (hG : ExplicitExpanders.Attach.IsNDLambda G n d lam)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hlam : lam ≤ (1 - δ) * d) (hm : 2 ≤ m) (h2m : 2 * m ≤ n)
    (hp : (m : ℝ) / n ≤ δ / 100) (ht : 0 < t) (hD : 30000 * t ≤ δ ^ 2 * ((m : ℝ) / n * d))
    (U : Finset V) (hU : U.card = m)
    (hrow : opNorm ((Bm G ((d : ℝ) / n)).submatrix (fun u : U => (u : V)) id) ≤
      Real.sqrt ((m : ℝ) / n) * opNorm (Bm G ((d : ℝ) / n)) + Real.sqrt d * Real.sqrt t)
    (hcol : ∀ j, ((U ∩ G.neighborFinset j).card : ℝ) < 2 * ((m : ℝ) / n * d))
    (Q : Finset V → Prop) [DecidablePred Q]
    (hQ : ∀ W, Q W → Disjoint U W ∧
      (1 - δ / 2) * ((m : ℝ) / n * d) < opNorm (centeredBiadj G ((d : ℝ) / n) U W)) :
    (((Finset.powersetCard m (Finset.univ : Finset V)).filter Q).card : ℝ) ≤
      (m : ℝ) * (((n - m : ℕ) : ℝ) + 1) * Real.exp (-t) * ((n - m).choose m : ℝ) := by
  classical
  have hcard : Fintype.card V = n := hG.2.1
  have hn : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set c : ℝ := (d : ℝ) / n with hcdef
  have hc0 : 0 ≤ c := by positivity
  have hdn : (d : ℝ) ≤ n := by
    obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    have := G.degree_lt_card_verts v
    rw [hG.1 v, hcard] at this
    exact_mod_cast this.le
  have hκ : Fintype.card {v : V // v ∉ U} = n - m := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hU, hcard]
  let F : Matrix U {v : V // v ∉ U} ℝ :=
    (Bm G c).submatrix (fun u : U => (u : V)) (fun j : {v : V // v ∉ U} => (j : V))
  have hF : opNorm F ≤ opNorm ((Bm G c).submatrix (fun u : U => (u : V)) id) := by
    have : F = ((Bm G c).submatrix (fun u : U => (u : V)) id).submatrix id
        (fun j : {v : V // v ∉ U} => (j : V)) := rfl
    rw [this]
    exact opNorm_submatrix_le _ _ _ (fun a b h => h) Subtype.val_injective
  have hc1 : c ≤ 1 := div_le_one_of_le₀ hdn hnR.le
  have hcolF : ∀ j : {v : V // v ∉ U}, Real.sqrt (∑ u, F u j ^ 2) ≤
      Real.sqrt (3 * ((m : ℝ) / n * d)) := by
    intro j
    apply Real.sqrt_le_sqrt
    have h1 := Bm_col_sq G c hc0 U j
    have h2 := hcol j
    rw [hU] at h1
    have h3 : (m : ℝ) * c ^ 2 ≤ (m : ℝ) / n * d := by
      have e : (m : ℝ) * c ^ 2 = ((m : ℝ) / n * d) * c := by rw [hcdef]; ring
      rw [e]
      have : 0 ≤ (m : ℝ) / n * d := by positivity
      nlinarith
    change ∑ u : U, Bm G c u j ^ 2 ≤ _
    linarith
  have hmR : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h2mR : 2 * (m : ℝ) ≤ n := by exact_mod_cast h2m
  have hκR : ((Fintype.card {v : V // v ∉ U} : ℕ) : ℝ) = (n : ℝ) - m := by
    rw [hκ, Nat.cast_sub (by omega)]
  have hβ := Bm_opNorm G n d lam ((1 - δ) * d) hG hn
    (mul_nonneg (by linarith) (Nat.cast_nonneg _)) hlam
  have L := sample_cols F m (by rw [Fintype.card_coe, hU]; omega) (by rw [hκ]; omega)
    (by rw [hκ]; omega) _ hcolF t ht
    (fun W' : Finset {v : V // v ∉ U} => Q (W'.map (Function.Embedding.subtype _)))
    (fun W' hW' => by
      obtain ⟨_, hbad⟩ := hQ _ hW'
      by_contra hle
      push Not at hle
      rw [hκR] at hle
      set W := W'.map (Function.Embedding.subtype fun v : V => v ∉ U) with hWdef
      have hw : ∀ w : W, ∃ a ∈ W', (a : V) = w.1 := fun w => by
        have := Finset.mem_map.1 w.2
        simpa using this
      let ψ : W → W' := fun w => ⟨(hw w).choose, (hw w).choose_spec.1⟩
      have hψ : Function.Injective ψ := by
        intro a b hab
        have h1 := (hw a).choose_spec.2
        have h2 := (hw b).choose_spec.2
        have h3 : (hw a).choose = (hw b).choose := congrArg Subtype.val hab
        apply Subtype.ext
        rw [← h1, ← h2, h3]
      have heq : centeredBiadj G c U W =
          (F.submatrix id (fun j : W' => (j : {v : V // v ∉ U}))).submatrix id ψ := by
        rw [centered_eq]
        ext u w
        simp only [Matrix.submatrix_apply, id, F, ψ]
        rw [(hw w).choose_spec.2]
      have hZ1 : opNorm (centeredBiadj G c U W) ≤
          opNorm (F.submatrix id (fun j : W' => (j : {v : V // v ∉ U}))) := by
        rw [heq]; exact opNorm_submatrix_le _ _ _ (fun a b h => h) hψ
      have hZ : opNorm (centeredBiadj G c U W) ≤
          Real.sqrt ((m : ℝ) / ((n : ℝ) - m)) *
            opNorm ((Bm G c).submatrix (fun u : U => (u : V)) id) +
          Real.sqrt (3 * ((m : ℝ) / n * d)) * Real.sqrt t := by
        have := mul_le_mul_of_nonneg_left hF (Real.sqrt_nonneg ((m : ℝ) / ((n : ℝ) - m)))
        linarith
      have := alg (n : ℝ) (m : ℝ) d δ t (opNorm (Bm G c)) _ _ hmR h2mR (Nat.cast_nonneg _) hδ hp
        ht hD hβ (opNorm_nonneg' _) hrow hZ
      linarith)
  rw [Fintype.card_coe, hU, hκ] at L
  refine le_trans ?_ L
  norm_cast
  apply Finset.card_le_card_of_injOn (fun W => W.subtype fun v : V => v ∉ U)
  · intro W hW
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hW
    have hdisj := (hQ W hW.2).1
    have hall : ∀ x ∈ W, x ∉ U := fun x hx hxU =>
      Finset.disjoint_left.1 hdisj hxU hx
    have hfilt : W.filter (fun v : V => v ∉ U) = W := Finset.filter_true_of_mem hall
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, by rw [Finset.card_subtype, hfilt]; exact hW.1.2⟩, ?_⟩
    show Q ((W.subtype fun v : V => v ∉ U).map (Function.Embedding.subtype _))
    rw [Finset.subtype_map, hfilt]
    exact hW.2
  · intro W1 hW1 W2 hW2 h12
    rw [Finset.mem_coe, Finset.mem_filter] at hW1 hW2
    have a1 : ∀ x ∈ W1, x ∉ U := fun x hx hxU =>
      Finset.disjoint_left.1 (hQ W1 hW1.2).1 hxU hx
    have a2 : ∀ x ∈ W2, x ∉ U := fun x hx hxU =>
      Finset.disjoint_left.1 (hQ W2 hW2.2).1 hxU hx
    have := congrArg (fun s => s.map (Function.Embedding.subtype fun v : V => v ∉ U)) h12
    simp only [Finset.subtype_map] at this
    rwa [Finset.filter_true_of_mem a1, Finset.filter_true_of_mem a2] at this

theorem num_bound (N a : ℝ) (hN : 2 ≤ N) :
    4 * N ^ 2 * Real.exp (-((a + 4) * Real.log N)) ≤ N ^ (-a) := by
  rw [Real.rpow_def_of_pos (by linarith)]
  have e : -((a + 4) * Real.log N) = Real.log N * (-a) + -(4 * Real.log N) := by ring
  rw [e, Real.exp_add]
  have e2 : Real.exp (-(4 * Real.log N)) = (N ^ 4)⁻¹ := by
    rw [Real.exp_neg]
    congr 1
    have := Real.exp_nat_mul (Real.log N) 4
    push_cast at this
    rw [this, Real.exp_log (by linarith)]
  rw [e2]
  have hpos := Real.exp_pos (Real.log N * (-a))
  have h4 : 4 * N ^ 2 * (N ^ 4)⁻¹ ≤ 1 := by
    have hN0 : 0 < N := by linarith
    rw [show 4 * N ^ 2 * (N ^ 4)⁻¹ = 4 / N ^ 2 by field_simp]
    rw [div_le_one (by positivity)]
    nlinarith
  calc 4 * N ^ 2 * (Real.exp (Real.log N * (-a)) * (N ^ 4)⁻¹)
      = (4 * N ^ 2 * (N ^ 4)⁻¹) * Real.exp (Real.log N * (-a)) := by ring
    _ ≤ 1 * Real.exp (Real.log N * (-a)) := mul_le_mul_of_nonneg_right h4 hpos.le
    _ = _ := one_mul _

open Classical in
theorem main_L22N {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n d m : ℕ) (lam δ a : ℝ) (ha : 0 < a) (hG : ExplicitExpanders.Attach.IsNDLambda G n d lam)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hlam : lam ≤ (1 - δ) * d) (hm : 2 ≤ m) (hp : (m : ℝ) / n ≤ δ / 100)
    (hD : 30000 * (a + 4) * δ ^ (-2 : ℤ) * Real.log n ≤ (m : ℝ) / n * d) :
    UniformProbGE
      (((Finset.powersetCard m (Finset.univ : Finset V)) ×ˢ
        (Finset.powersetCard m (Finset.univ : Finset V))).filter fun UW => Disjoint UW.1 UW.2)
      (fun UW => opNorm (centeredBiadj G ((d : ℝ) / n) UW.1 UW.2) ≤ (1 - δ / 2) * ((m : ℝ) / n * d))
      (1 - (n : ℝ) ^ (-a)) := by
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
  have hn : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hN2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
  have ht : 0 < (a + 4) * Real.log n := by positivity
  have hD' : 30000 * ((a + 4) * Real.log n) ≤ δ ^ 2 * ((m : ℝ) / n * d) := by
    have e : δ ^ (-2 : ℤ) = (δ ^ 2)⁻¹ := by rw [_root_.zpow_neg]; rfl
    rw [e] at hD
    have hδ2 : 0 < δ ^ 2 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hD hδ2.le
    have e2 : δ ^ 2 * (30000 * (a + 4) * (δ ^ 2)⁻¹ * Real.log n) =
        30000 * ((a + 4) * Real.log n) := by field_simp
    linarith
  have hD0 : 0 ≤ (m : ℝ) / n * d := by positivity
  have hDt : (a + 4) * Real.log n ≤ ((m : ℝ) / n * d) / 3 := by
    have : δ ^ 2 ≤ 1 := by nlinarith
    have : δ ^ 2 * ((m : ℝ) / n * d) ≤ (m : ℝ) / n * d := by nlinarith
    linarith
  set t := (a + 4) * Real.log n with htdef
  set D := (m : ℝ) / n * d with hDdef
  set P := Finset.powersetCard m (Finset.univ : Finset V) with hPdef
  set K : ℕ := (n - m).choose m with hKdef
  have hPcard : P.card = n.choose m := by
    rw [hPdef, Finset.card_powersetCard, Finset.card_univ, hcardV]
  have hScard : ((P ×ˢ P).filter fun UW : Finset V × Finset V => Disjoint UW.1 UW.2).card =
      n.choose m * K := by
    rw [card_filter_prod]
    have hU' : ∀ U ∈ P, (P.filter fun W => Disjoint (U, W).1 (U, W).2).card = K := by
      intro U hU
      rw [hPdef, Finset.mem_powersetCard] at hU
      have := card_disj_eq V m U hU.2
      rw [hcardV] at this
      exact this
    rw [Finset.sum_congr rfl hU', Finset.sum_const, smul_eq_mul, hPcard]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (P ×ˢ P).filter fun UW : Finset V × Finset V => Disjoint UW.1 UW.2)
    (fun UW : Finset V × Finset V =>
      opNorm (centeredBiadj G ((d : ℝ) / n) UW.1 UW.2) ≤ (1 - δ / 2) * D)
  -- the bad pairs
  have key : ((((P ×ˢ P).filter fun UW : Finset V × Finset V => Disjoint UW.1 UW.2).filter
      fun UW : Finset V × Finset V =>
        ¬ opNorm (centeredBiadj G ((d : ℝ) / n) UW.1 UW.2) ≤ (1 - δ / 2) * D).card : ℝ) ≤
      (n : ℝ) ^ (-a) * ((n.choose m * K : ℕ) : ℝ) := by
    classical
    rw [Finset.filter_filter, card_filter_prod]
    push_cast
    have hg : ∀ U ∈ P, ((P.filter fun W => Disjoint U W ∧
        ¬ opNorm (centeredBiadj G ((d : ℝ) / n) U W) ≤ (1 - δ / 2) * D).card : ℝ) ≤
        (if Real.sqrt ((m : ℝ) / n) * opNorm (Bm G ((d : ℝ) / n)) + Real.sqrt d * Real.sqrt t <
          opNorm ((Bm G ((d : ℝ) / n)).submatrix (fun u : U => (u : V)) id) then (K : ℝ) else 0) +
        (if ∃ j, 2 * D ≤ ((U ∩ G.neighborFinset j).card : ℝ) then (K : ℝ) else 0) +
        (m : ℝ) * (((n - m : ℕ) : ℝ) + 1) * Real.exp (-t) * (K : ℝ) := by
      intro U hU
      rw [hPdef, Finset.mem_powersetCard] at hU
      have hK := card_disj V m U hU.2 (fun W => Disjoint U W ∧
        ¬ opNorm (centeredBiadj G ((d : ℝ) / n) U W) ≤ (1 - δ / 2) * D) (fun W h => h.1)
      rw [hcardV] at hK
      have hK0 : (0 : ℝ) ≤ (m : ℝ) * (((n - m : ℕ) : ℝ) + 1) * Real.exp (-t) * (K : ℝ) := by
        positivity
      by_cases hr : Real.sqrt ((m : ℝ) / n) * opNorm (Bm G ((d : ℝ) / n)) +
          Real.sqrt d * Real.sqrt t <
          opNorm ((Bm G ((d : ℝ) / n)).submatrix (fun u : U => (u : V)) id)
      · rw [if_pos hr]
        have : (0 : ℝ) ≤ (if ∃ j, 2 * D ≤ ((U ∩ G.neighborFinset j).card : ℝ) then (K : ℝ) else 0) := by
          split_ifs <;> positivity
        linarith
      rw [if_neg hr]
      by_cases hc : ∃ j, 2 * D ≤ ((U ∩ G.neighborFinset j).card : ℝ)
      · rw [if_pos hc]; linarith
      rw [if_neg hc]
      push Not at hc
      have := goodU_bound G n d m lam δ t hG hδ hδ1 hlam hm h2m hp ht hD' U hU.2 (not_lt.1 hr) hc
        (fun W => Disjoint U W ∧
          ¬ opNorm (centeredBiadj G ((d : ℝ) / n) U W) ≤ (1 - δ / 2) * D)
        (fun W h => ⟨h.1, not_le.1 h.2⟩)
      linarith
    refine le_trans (Finset.sum_le_sum hg) ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
      Finset.sum_const, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      nsmul_eq_mul, hPcard]
    have hr := rowBad_count G n d m lam hG hn (by omega) t ht
      (fun U => Real.sqrt ((m : ℝ) / n) * opNorm (Bm G ((d : ℝ) / n)) + Real.sqrt d * Real.sqrt t <
          opNorm ((Bm G ((d : ℝ) / n)).submatrix (fun u : U => (u : V)) id)) (fun U h => h)
    have hc := colBad_count G n d m lam hG (by omega)
      (fun U => ∃ j, 2 * D ≤ ((U ∩ G.neighborFinset j).card : ℝ)) (fun U h => h)
    have hexp : Real.exp (-((m : ℝ) / n * d / 3)) ≤ Real.exp (-t) :=
      Real.exp_le_exp.2 (by rw [hDdef] at hDt; linarith)
    have hmR : (m : ℝ) ≤ n := by exact_mod_cast (by omega : m ≤ n)
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hnm : (((n - m : ℕ) : ℝ) + 1) ≤ n := by
      rw [Nat.cast_sub (by omega)]; linarith
    have hnum := num_bound (n : ℝ) a hN2
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    have hC0 : (0 : ℝ) ≤ n.choose m := Nat.cast_nonneg _
    have he0 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
    have hmn2 : (m : ℝ) * (((n - m : ℕ) : ℝ) + 1) ≤ n * n :=
      mul_le_mul hmR hnm (by positivity) hnR.le
    have hcoef : (n : ℝ) * (n + 1) * Real.exp (-t) + n * Real.exp (-t) +
        (m : ℝ) * (((n - m : ℕ) : ℝ) + 1) * Real.exp (-t) ≤ (n : ℝ) ^ (-a) := by
      have h1 : (n : ℝ) * (n + 1) + n + (m : ℝ) * (((n - m : ℕ) : ℝ) + 1) ≤ 4 * (n : ℝ) ^ 2 := by
        nlinarith
      have h2 := mul_le_mul_of_nonneg_right h1 he0
      linarith
    have hXK := mul_le_mul_of_nonneg_right hr hK0
    have hYK := mul_le_mul_of_nonneg_right hc hK0
    have hYK2 := mul_le_mul_of_nonneg_right hexp
      (by positivity : (0 : ℝ) ≤ n * (n.choose m : ℝ) * K)
    have hfin := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hC0 hK0)
    linarith
  rw [hScard] at hsplit
  have hs' := congrArg (fun k : ℕ => (k : ℝ)) hsplit
  simp only [Nat.cast_add, Nat.cast_mul] at hs'
  have : ((((P ×ˢ P).filter fun UW : Finset V × Finset V => Disjoint UW.1 UW.2).card : ℕ) : ℝ) =
      (n.choose m : ℝ) * K := by rw [hScard]; push_cast; ring
  rw [this]
  rw [Nat.cast_mul] at key
  linarith

end MHx_L22N

open Classical in
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n d m : ℕ) (lam δ a : ℝ) (ha : 0 < a) (hG : ExplicitExpanders.Attach.IsNDLambda G n d lam)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hlam : lam ≤ (1 - δ) * d) (hm : 2 ≤ m) (hp : (m : ℝ) / n ≤ δ / 100)
    (hD : 30000 * (a + 4) * δ ^ (-2 : ℤ) * Real.log n ≤ (m : ℝ) / n * d) :
    UniformProbGE
      (((Finset.powersetCard m (Finset.univ : Finset V)) ×ˢ
        (Finset.powersetCard m (Finset.univ : Finset V))).filter fun UW => Disjoint UW.1 UW.2)
      (fun UW => opNorm (centeredBiadj G ((d : ℝ) / n) UW.1 UW.2) ≤ (1 - δ / 2) * ((m : ℝ) / n * d))
      (1 - (n : ℝ) ^ (-a)) :=
  MHx_L22N.main_L22N G n d m lam δ a ha hG hδ hδ1 hlam hm hp hD
