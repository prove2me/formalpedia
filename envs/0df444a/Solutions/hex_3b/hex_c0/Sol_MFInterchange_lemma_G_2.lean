-- Prove2me | solution 1 for MFInterchange.lemma_G_2
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T03:53:28.377307+00:00
-- url     : https://prove2.me/submissions/eb25b079-d0c4-4225-9418-17c120ca829d

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

/-!
# Lemma G.2 (MFInterchange): kernel, spectral gap and KMS Poincaré inequality of `L_{S_n}`

The first part is a verbatim copy of the Apache-2.0 PaperLib library (as used in the accepted
proof of `DaviesMFHeis.proposition_3_7`) containing the Caputo–Liggett–Richthammer proof of
Aldous' spectral gap conjecture. The second part (namespace `MFInterchange.G2Aux`) transfers it to
`L_{S_n}` on `Op d n` for the complete graph, where the random-walk gap is `n`.
-/

noncomputable section

open scoped Matrix InnerProductSpace
namespace SimpleGraph
section AlgebraicConnectivity

/-- The algebraic connectivity (Fiedler value) $a(G)$ of a finite simple graph $G$ on vertex set
$V$, defined variationally as the infimum of the Laplacian Rayleigh quotient
$\frac{1}{2} \sum_{x, y \in V,\; x \sim y} (u(x) - u(y))^2$ over all unit vectors
$u : V \to \mathbb{R}$ orthogonal to the constant vector ($\sum_x u(x)^2 = 1$ and
$\sum_x u(x) = 0$). On subsingleton vertex sets, the feasible set is empty and the infimum
evaluates to $0$. -/
noncomputable def algebraicConnectivity {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  let _ := Classical.decRel G.Adj
  sInf {r : ℝ | ∃ u : V → ℝ, (∑ x : V, u x ^ 2) = 1 ∧ (∑ x : V, u x) = 0 ∧
    r = (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, if G.Adj x y then (u x - u y) ^ 2 else 0}

/-- Definitional unfolding of `SimpleGraph.algebraicConnectivity`. -/
lemma algebraicConnectivity_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.algebraicConnectivity =
      sInf {r : ℝ | ∃ u : V → ℝ, (∑ x : V, u x ^ 2) = 1 ∧ (∑ x : V, u x) = 0 ∧
        r = (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, if G.Adj x y then (u x - u y) ^ 2 else 0} := by
  unfold algebraicConnectivity
  congr!

private lemma dotProduct_lapMatrix_mulVec_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V → ℝ) :
    u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) =
      (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, if G.Adj x y then (u x - u y) ^ 2 else 0 := by
  rw [← Matrix.toLinearMap₂'_apply', G.lapMatrix_toLinearMap₂' ℝ u]
  ring

private lemma rayleigh_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V → ℝ) :
    0 ≤ (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, if G.Adj x y then (u x - u y) ^ 2 else 0 :=
  mul_nonneg (by norm_num) <| Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
    split_ifs <;> positivity

private lemma bddBelow_rayleighSet {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    BddBelow {r : ℝ | ∃ u : V → ℝ, (∑ x : V, u x ^ 2) = 1 ∧ (∑ x : V, u x) = 0 ∧
      r = (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, if G.Adj x y then (u x - u y) ^ 2 else 0} :=
  ⟨0, by rintro r ⟨u, _, _, rfl⟩; exact rayleigh_nonneg G u⟩

private lemma inner_euclideanSpace_eq_dotProduct {V : Type*} [Fintype V]
    (x y : EuclideanSpace ℝ V) :
    ⟪x, y⟫_ℝ = (WithLp.ofLp x) ⬝ᵥ (WithLp.ofLp y) := by
  rw [PiLp.inner_apply]
  simp only [dotProduct, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma norm_sq_euclideanSpace_eq_sum_sq {V : Type*} [Fintype V]
    (x : EuclideanSpace ℝ V) :
    ‖x‖ ^ 2 = ∑ v : V, (WithLp.ofLp x v) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

private lemma ofLp_mulVec_eq_sum_repr {V ι : Type*} [Fintype V] [Fintype ι]
    (A : Matrix V V ℝ) (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) (lam : ι → ℝ)
    (hb_eig : ∀ i, A *ᵥ ⇑(b i) = lam i • ⇑(b i)) (v : EuclideanSpace ℝ V) :
    (WithLp.ofLp v) ⬝ᵥ (A *ᵥ WithLp.ofLp v) = ∑ i : ι, lam i * ⟪b i, v⟫_ℝ ^ 2 := by
  have hv_repr : v = ∑ i : ι, ⟪b i, v⟫_ℝ • b i := (b.sum_repr' v).symm
  have hAv : WithLp.toLp 2 (A *ᵥ WithLp.ofLp v) =
      ∑ i : ι, (⟪b i, v⟫_ℝ * lam i) • b i := by
    have h1 : A *ᵥ WithLp.ofLp v = ∑ i : ι, ⟪b i, v⟫_ℝ • (A *ᵥ ⇑(b i)) := by
      conv_lhs => rw [hv_repr]
      rw [show WithLp.ofLp (∑ i : ι, ⟪b i, v⟫_ℝ • b i) = ∑ i : ι, ⟪b i, v⟫_ℝ • ⇑(b i) by
        ext x; simp]
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mulVec_smul]
    apply PiLp.ext
    intro x
    change (A *ᵥ WithLp.ofLp v) x = WithLp.ofLp (∑ i : ι, (⟪b i, v⟫_ℝ * lam i) • b i) x
    rw [h1, WithLp.ofLp_sum]
    simp only [hb_eig, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  calc
    (WithLp.ofLp v) ⬝ᵥ (A *ᵥ WithLp.ofLp v)
        = ⟪v, WithLp.toLp 2 (A *ᵥ WithLp.ofLp v)⟫_ℝ := by
          simpa using (inner_euclideanSpace_eq_dotProduct v
            (WithLp.toLp 2 (A *ᵥ WithLp.ofLp v))).symm
    _ = ⟪v, ∑ i : ι, (⟪b i, v⟫_ℝ * lam i) • b i⟫_ℝ := by rw [hAv]
    _ = ∑ i : ι, (⟪b i, v⟫_ℝ * lam i) * ⟪v, b i⟫_ℝ := by
          rw [inner_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [inner_smul_right]
    _ = ∑ i : ι, lam i * ⟪b i, v⟫_ℝ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [real_inner_comm v (b i)]
          ring

/-- The variational characterization of `SimpleGraph.algebraicConnectivity` in terms of the
Laplacian quadratic form $u^\top L(G) u$. -/
theorem algebraicConnectivity_eq_sInf_lapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.algebraicConnectivity =
      sInf {r : ℝ | ∃ u : V → ℝ, (∑ x : V, u x ^ 2) = 1 ∧ (∑ x : V, u x) = 0 ∧
        r = u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u)} := by
  rw [algebraicConnectivity_def]
  congr 1
  ext r
  simp [dotProduct_lapMatrix_mulVec_eq]

/-- On any subsingleton vertex set, `SimpleGraph.algebraicConnectivity` equals $0$. -/
theorem algebraicConnectivity_of_subsingleton {V : Type*} [Fintype V] [Subsingleton V]
    (G : SimpleGraph V) :
    G.algebraicConnectivity = 0 := by
  classical
  rw [algebraicConnectivity_def]
  suffices {r : ℝ | ∃ u : V → ℝ, (∑ x : V, u x ^ 2) = 1 ∧ (∑ x : V, u x) = 0 ∧
      r = (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, if G.Adj x y then (u x - u y) ^ 2 else 0} = ∅ by
    rw [this, Real.sInf_empty]
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro u hu1 hu0 _
  by_cases hne : Nonempty V
  · obtain ⟨x₀⟩ := hne
    have huniq : Finset.univ = ({x₀} : Finset V) := by
      ext x; simp [Subsingleton.elim x x₀]
    rw [huniq, Finset.sum_singleton] at hu0 hu1
    rw [hu0] at hu1
    norm_num at hu1
  · have : IsEmpty V := not_nonempty_iff.mp hne
    simp at hu1

/-- `SimpleGraph.algebraicConnectivity` is always nonnegative. -/
theorem algebraicConnectivity_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) :
    0 ≤ G.algebraicConnectivity := by
  classical
  rw [algebraicConnectivity_def]
  exact Real.sInf_nonneg fun r ⟨u, _, _, hr⟩ ↦ hr ▸ rayleigh_nonneg G u

/-- Variational Rayleigh lower bound (edge-difference form): for every mean-zero vector
$u : V \to \mathbb{R}$, $a(G) \sum_x u(x)^2 \le \frac{1}{2} \sum_{x \sim y} (u(x) - u(y))^2$. -/
theorem algebraicConnectivity_mul_sum_sq_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u : V → ℝ} (hu : ∑ x : V, u x = 0) :
    G.algebraicConnectivity * ∑ x : V, u x ^ 2 ≤
      (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, if G.Adj x y then (u x - u y) ^ 2 else 0 := by
  set s : ℝ := ∑ x : V, u x ^ 2
  have hs_nonneg : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_cases hs0 : s = 0
  · rw [hs0, mul_zero]; exact rayleigh_nonneg G u
  · set c : ℝ := (Real.sqrt s)⁻¹
    let v : V → ℝ := fun x ↦ c * u x
    have hc2 : c ^ 2 = s⁻¹ := by
      rw [inv_pow, Real.sq_sqrt hs_nonneg]
    have hv1 : ∑ x : V, v x ^ 2 = 1 := by
      calc
        ∑ x : V, (c * u x) ^ 2 = c ^ 2 * ∑ x : V, u x ^ 2 := by
          simp_rw [mul_pow, ← Finset.mul_sum]
        _ = s⁻¹ * s := by rw [hc2]
        _ = 1 := inv_mul_cancel₀ hs0
    have hv0 : ∑ x : V, v x = 0 := by
      have hsum : (∑ x : V, v x) = c * ∑ x : V, u x := by
        simp only [v, Finset.mul_sum]
      rw [hsum, hu, mul_zero]
    have hv_ray :
        (1 / 2 : ℝ) * (∑ x : V, ∑ y : V, if G.Adj x y then (v x - v y) ^ 2 else 0) =
          s⁻¹ * ((1 / 2 : ℝ) * ∑ x : V, ∑ y : V, if G.Adj x y then (u x - u y) ^ 2 else 0) := by
      have hterm : ∀ x y : V,
          (if G.Adj x y then (v x - v y) ^ 2 else 0) =
            c ^ 2 * (if G.Adj x y then (u x - u y) ^ 2 else 0) := by
        intro x y
        split_ifs
        · simp only [v]; ring
        · ring
      have hsum : (∑ x : V, ∑ y : V, if G.Adj x y then (v x - v y) ^ 2 else 0) =
          c ^ 2 * ∑ x : V, ∑ y : V, if G.Adj x y then (u x - u y) ^ 2 else 0 := by
        calc
          ∑ x : V, ∑ y : V, (if G.Adj x y then (v x - v y) ^ 2 else 0)
              = ∑ x : V, ∑ y : V, c ^ 2 * (if G.Adj x y then (u x - u y) ^ 2 else 0) := by
                refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ hterm x y
          _ = c ^ 2 * ∑ x : V, ∑ y : V, if G.Adj x y then (u x - u y) ^ 2 else 0 := by
                simp_rw [← Finset.mul_sum]
      rw [hsum, hc2]
      ring
    have hle : G.algebraicConnectivity ≤
        (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, if G.Adj x y then (v x - v y) ^ 2 else 0 := by
      rw [algebraicConnectivity_def]
      exact csInf_le (bddBelow_rayleighSet G) ⟨v, hv1, hv0, rfl⟩
    rw [hv_ray] at hle
    have hmul := mul_le_mul_of_nonneg_right hle hs_nonneg
    rwa [mul_comm s⁻¹, mul_assoc, inv_mul_cancel₀ hs0, mul_one] at hmul

/-- Variational Rayleigh lower bound (Laplacian quadratic-form version): for every mean-zero vector
$u : V \to \mathbb{R}$, $a(G) \sum_x u(x)^2 \le u^\top L(G) u$. -/
theorem algebraicConnectivity_mul_sum_sq_le_lapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u : V → ℝ} (hu : ∑ x : V, u x = 0) :
    G.algebraicConnectivity * ∑ x : V, u x ^ 2 ≤ u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) := by
  rw [dotProduct_lapMatrix_mulVec_eq]
  exact algebraicConnectivity_mul_sum_sq_le G hu

/-- Any nonzero mean-zero eigenvector of `G.lapMatrix ℝ` provides an upper bound on
`SimpleGraph.algebraicConnectivity`. -/
theorem algebraicConnectivity_le_of_eigenvector {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u : V → ℝ} {μ : ℝ}
    (hu_ne : u ≠ 0) (hu_sum : ∑ x : V, u x = 0) (heig : G.lapMatrix ℝ *ᵥ u = μ • u) :
    G.algebraicConnectivity ≤ μ := by
  have hsq_pos : 0 < ∑ x : V, u x ^ 2 := by
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hu_ne
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨x₀, Finset.mem_univ x₀, sq_pos_of_ne_zero hx₀⟩
  have hle := algebraicConnectivity_mul_sum_sq_le_lapMatrix G hu_sum
  have hdot : u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) = μ * ∑ x : V, u x ^ 2 := by
    rw [heig, dotProduct_smul, smul_eq_mul]
    congr 1
    simp [dotProduct, sq]
  rw [hdot] at hle
  exact le_of_mul_le_mul_right hle hsq_pos

/-- Exact spectral formula for `SimpleGraph.algebraicConnectivity` given an orthonormal eigenbasis
of `G.lapMatrix ℝ` whose `i₀`-th basis vector is constant and whose remaining eigenvalues achieve
their minimum `μ` at some `i₁ ≠ i₀`. -/
theorem algebraicConnectivity_eq_of_orthonormalBasis {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) (lam : ι → ℝ) (i₀ : ι) {c : ℝ} (μ : ℝ)
    (hb_eig : ∀ i, G.lapMatrix ℝ *ᵥ ⇑(b i) = lam i • ⇑(b i))
    (hb_const : ∀ x, b i₀ x = c)
    (hmin : ∀ i, i ≠ i₀ → μ ≤ lam i)
    (hatt : ∃ i₁, i₁ ≠ i₀ ∧ lam i₁ = μ) :
    G.algebraicConnectivity = μ := by
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hzero : b i₀ = 0 := PiLp.ext fun x ↦ by simp [hb_const x, hc0]
    have hnorm := b.orthonormal.1 i₀
    simp [hzero] at hnorm
  have hinner_i₀ : ∀ v : EuclideanSpace ℝ V, ⟪b i₀, v⟫_ℝ = c * ∑ x : V, WithLp.ofLp v x := by
    intro v
    rw [inner_euclideanSpace_eq_dotProduct, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    exact congrArg (· * WithLp.ofLp v x) (hb_const x)
  obtain ⟨i₁, hi₁_ne, hi₁_lam⟩ := hatt
  have hu₁_sq : ∑ x : V, (⇑(b i₁) x) ^ 2 = 1 := by
    rw [← norm_sq_euclideanSpace_eq_sum_sq (b i₁), b.orthonormal.1 i₁, one_pow]
  have hu₁_sum : ∑ x : V, ⇑(b i₁) x = 0 := by
    have horth : ⟪b i₀, b i₁⟫_ℝ = 0 := b.orthonormal.2 hi₁_ne.symm
    rw [hinner_i₀] at horth
    exact (mul_eq_zero.mp horth).resolve_left hc_ne
  have hle : G.algebraicConnectivity ≤ μ := by
    have hu₁_ne : (⇑(b i₁) : V → ℝ) ≠ 0 := by
      intro h0
      simp [h0] at hu₁_sq
    exact hi₁_lam ▸ algebraicConnectivity_le_of_eigenvector G hu₁_ne hu₁_sum (hb_eig i₁)
  have hge : μ ≤ G.algebraicConnectivity := by
    rw [algebraicConnectivity_eq_sInf_lapMatrix]
    refine le_csInf ⟨μ, ⇑(b i₁), hu₁_sq, hu₁_sum, ?_⟩ ?_
    · rw [hb_eig i₁, dotProduct_smul, smul_eq_mul, hi₁_lam]
      have hdot : (⇑(b i₁) : V → ℝ) ⬝ᵥ ⇑(b i₁) = 1 := by
        simpa [dotProduct, sq] using hu₁_sq
      rw [hdot, mul_one]
    · rintro r ⟨u, hu1, hu0, rfl⟩
      let v : EuclideanSpace ℝ V := WithLp.toLp 2 u
      have hv_norm : ∑ i : ι, ⟪b i, v⟫_ℝ ^ 2 = 1 := by
        have hparseval := b.sum_sq_norm_inner_right v
        simp only [Real.norm_eq_abs, sq_abs] at hparseval
        rw [hparseval, norm_sq_euclideanSpace_eq_sum_sq]
        exact hu1
      have hvi₀ : ⟪b i₀, v⟫_ℝ = 0 := by
        rw [hinner_i₀]
        simp [v, hu0]
      have hquad : u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) = ∑ i : ι, lam i * ⟪b i, v⟫_ℝ ^ 2 :=
        ofLp_mulVec_eq_sum_repr (G.lapMatrix ℝ) b lam hb_eig v
      rw [hquad]
      calc
        μ = μ * ∑ i : ι, ⟪b i, v⟫_ℝ ^ 2 := by rw [hv_norm, mul_one]
        _ = ∑ i : ι, μ * ⟪b i, v⟫_ℝ ^ 2 := Finset.mul_sum _ _ _
        _ ≤ ∑ i : ι, lam i * ⟪b i, v⟫_ℝ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          by_cases hi : i = i₀
          · subst hi; simp [hvi₀]
          · exact mul_le_mul_of_nonneg_right (hmin i hi) (sq_nonneg _)
  exact le_antisymm hle hge

/-- On any nontrivial finite vertex set, `SimpleGraph.algebraicConnectivity` is attained by a
unit mean-zero eigenvector of `G.lapMatrix ℝ`. -/
theorem exists_unit_eigenvector_algebraicConnectivity {V : Type*} [Fintype V] [Nontrivial V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ u : V → ℝ, (∑ x : V, u x ^ 2) = 1 ∧ (∑ x : V, u x) = 0 ∧
      G.lapMatrix ℝ *ᵥ u = G.algebraicConnectivity • u := by
  let ones : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
  let W : Submodule ℝ (EuclideanSpace ℝ V) := (ℝ ∙ ones)ᗮ
  have hmem_W : ∀ v : EuclideanSpace ℝ V, v ∈ W ↔ ∑ x : V, WithLp.ofLp v x = 0 := by
    intro v
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    rw [inner_euclideanSpace_eq_dotProduct, dotProduct]
    simp [ones]
  let L : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := Matrix.toEuclideanLin (G.lapMatrix ℝ)
  have hL_symm : L.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (G.isHermitian_lapMatrix ℝ)
  have hL_ones : L ones = 0 := by
    apply PiLp.ext
    intro x
    have hrow := congr_fun (G.lapMatrix_mulVec_const_eq_zero (R := ℝ)) x
    simpa [L, Matrix.toLpLin_apply, ones, Pi.one_def] using hrow
  have hW_inv : ∀ v ∈ W, L v ∈ W := by
    intro v hv
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hv ⊢
    rw [hL_symm v ones, hL_ones, inner_zero_right]
  let LW : W →ₗ[ℝ] W := L.restrict hW_inv
  have hLW_symm : LW.IsSymmetric := hL_symm.restrict_invariant hW_inv
  set m : ℕ := Module.finrank ℝ W
  have hm_pos : 0 < m := by
    obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne V
    let w₀ : EuclideanSpace ℝ V :=
      WithLp.toLp 2 (fun x : V ↦ (if x = x₀ then (1 : ℝ) else 0) - if x = x₁ then 1 else 0)
    have hw₀_mem : w₀ ∈ W := by
      rw [hmem_W]
      simp [w₀, Finset.sum_sub_distrib]
    have hw₀_ne : (⟨w₀, hw₀_mem⟩ : W) ≠ 0 := by
      intro h0
      have hx₀ := congr_fun (congrArg WithLp.ofLp (congrArg Subtype.val h0)) x₀
      simp [w₀, hne] at hx₀
    have : Nontrivial W := ⟨⟨⟨w₀, hw₀_mem⟩, 0, hw₀_ne⟩⟩
    exact Module.finrank_pos
  let bW : OrthonormalBasis (Fin m) ℝ W := hLW_symm.eigenvectorBasis rfl
  let lamW : Fin m → ℝ := hLW_symm.eigenvalues rfl
  let kmin : Fin m := ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩
  have hmin : ∀ i : Fin m, lamW kmin ≤ lamW i := fun i ↦
    hLW_symm.eigenvalues_antitone rfl (by simp only [kmin, Fin.le_def]; omega)
  let u₀ : V → ℝ := WithLp.ofLp (bW kmin : EuclideanSpace ℝ V)
  have hu₀_sq : ∑ x : V, u₀ x ^ 2 = 1 := by
    rw [← norm_sq_euclideanSpace_eq_sum_sq (bW kmin : EuclideanSpace ℝ V)]
    change ‖(bW kmin : W)‖ ^ 2 = 1
    rw [bW.orthonormal.1 kmin, one_pow]
  have hu₀_sum : ∑ x : V, u₀ x = 0 := (hmem_W (bW kmin : EuclideanSpace ℝ V)).mp (bW kmin).2
  have hu₀_eig : G.lapMatrix ℝ *ᵥ u₀ = lamW kmin • u₀ := by
    have h1 : LW (bW kmin) = lamW kmin • bW kmin :=
      hLW_symm.apply_eigenvectorBasis rfl kmin
    have h2 : L (bW kmin : EuclideanSpace ℝ V) =
        lamW kmin • (bW kmin : EuclideanSpace ℝ V) := congrArg Subtype.val h1
    have h3 : G.lapMatrix ℝ *ᵥ u₀ =
        WithLp.ofLp (L (bW kmin : EuclideanSpace ℝ V)) := rfl
    rw [h3, h2]
    rfl
  have hle : G.algebraicConnectivity ≤ lamW kmin := by
    have hu₀_ne : u₀ ≠ 0 := by
      intro h0
      simp [h0] at hu₀_sq
    exact algebraicConnectivity_le_of_eigenvector G hu₀_ne hu₀_sum hu₀_eig
  have hge : lamW kmin ≤ G.algebraicConnectivity := by
    rw [algebraicConnectivity_eq_sInf_lapMatrix]
    refine le_csInf ⟨lamW kmin, u₀, hu₀_sq, hu₀_sum, ?_⟩ ?_
    · rw [hu₀_eig, dotProduct_smul, smul_eq_mul]
      have hdot : u₀ ⬝ᵥ u₀ = 1 := by simpa [dotProduct, sq] using hu₀_sq
      rw [hdot, mul_one]
    · rintro r ⟨u, hu1, hu0, rfl⟩
      let v : EuclideanSpace ℝ V := WithLp.toLp 2 u
      have hv_mem : v ∈ W := (hmem_W v).mpr hu0
      let w : W := ⟨v, hv_mem⟩
      have hw_norm : ∑ i : Fin m, ⟪bW i, w⟫_ℝ ^ 2 = 1 := by
        have hparseval := bW.sum_sq_norm_inner_right w
        simp only [Real.norm_eq_abs, sq_abs] at hparseval
        rw [hparseval]
        change ‖v‖ ^ 2 = 1
        rw [norm_sq_euclideanSpace_eq_sum_sq]
        exact hu1
      have hw_quad : u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) = ∑ i : Fin m, lamW i * ⟪bW i, w⟫_ℝ ^ 2 := by
        have hrepr : w = ∑ i : Fin m, ⟪bW i, w⟫_ℝ • bW i := (bW.sum_repr' w).symm
        have hLWw : LW w = ∑ i : Fin m, (⟪bW i, w⟫_ℝ * lamW i) • bW i := by
          conv_lhs => rw [hrepr]
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have heig_i : LW (bW i) = lamW i • bW i :=
            hLW_symm.apply_eigenvectorBasis rfl i
          rw [map_smul, heig_i, smul_smul, mul_comm]
        calc
          u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) = ⟪v, L v⟫_ℝ :=
            (inner_euclideanSpace_eq_dotProduct v (L v)).symm
          _ = ⟪w, LW w⟫_ℝ := rfl
          _ = ⟪w, ∑ i : Fin m, (⟪bW i, w⟫_ℝ * lamW i) • bW i⟫_ℝ := by rw [hLWw]
          _ = ∑ i : Fin m, (⟪bW i, w⟫_ℝ * lamW i) * ⟪w, bW i⟫_ℝ := by
                rw [inner_sum]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [inner_smul_right]
          _ = ∑ i : Fin m, lamW i * ⟪bW i, w⟫_ℝ ^ 2 := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [real_inner_comm w (bW i)]
                ring
      rw [hw_quad]
      calc
        lamW kmin = lamW kmin * ∑ i : Fin m, ⟪bW i, w⟫_ℝ ^ 2 := by rw [hw_norm, mul_one]
        _ = ∑ i : Fin m, lamW kmin * ⟪bW i, w⟫_ℝ ^ 2 := Finset.mul_sum _ _ _
        _ ≤ ∑ i : Fin m, lamW i * ⟪bW i, w⟫_ℝ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hmin i) (sq_nonneg _)
  have heq : G.algebraicConnectivity = lamW kmin := le_antisymm hle hge
  exact ⟨u₀, hu₀_sq, hu₀_sum, heq.symm ▸ hu₀_eig⟩

/-- On any nontrivial finite vertex set, `SimpleGraph.algebraicConnectivity` is the least element of
the variational Rayleigh-quotient set. -/
theorem isLeast_algebraicConnectivity {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsLeast {r : ℝ | ∃ u : V → ℝ, (∑ x : V, u x ^ 2) = 1 ∧ (∑ x : V, u x) = 0 ∧
      r = (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, if G.Adj x y then (u x - u y) ^ 2 else 0}
      G.algebraicConnectivity := by
  classical
  refine ⟨?_, ?_⟩
  · obtain ⟨u, hu1, hu0, heig⟩ := exists_unit_eigenvector_algebraicConnectivity G
    refine ⟨u, hu1, hu0, ?_⟩
    rw [← dotProduct_lapMatrix_mulVec_eq, heig, dotProduct_smul, smul_eq_mul]
    have hdot : u ⬝ᵥ u = 1 := by simpa [dotProduct, sq] using hu1
    rw [hdot, mul_one]
  · rintro r ⟨u, hu1, hu0, rfl⟩
    have hle := algebraicConnectivity_mul_sum_sq_le G hu0
    rwa [hu1, mul_one] at hle

private lemma algebraicConnectivity_le_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    H.algebraicConnectivity ≤ G.algebraicConnectivity := by
  classical
  by_cases hsub : Subsingleton V
  · have : Subsingleton W := e.symm.toEquiv.subsingleton
    rw [algebraicConnectivity_of_subsingleton, algebraicConnectivity_of_subsingleton]
  · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨u, hu1, hu0, heig⟩ := exists_unit_eigenvector_algebraicConnectivity G
    have hG : G.algebraicConnectivity =
        (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, if G.Adj x y then (u x - u y) ^ 2 else 0 := by
      rw [← dotProduct_lapMatrix_mulVec_eq, heig, dotProduct_smul, smul_eq_mul]
      have hdot : u ⬝ᵥ u = 1 := by simpa [dotProduct, sq] using hu1
      rw [hdot, mul_one]
    have hv1 : ∑ y : W, (u (e.symm y)) ^ 2 = 1 := by
      rw [← hu1]; exact Equiv.sum_comp e.symm.toEquiv (fun x ↦ u x ^ 2)
    have hv0 : ∑ y : W, u (e.symm y) = 0 := by
      rw [← hu0]; exact Equiv.sum_comp e.symm.toEquiv u
    have hH := algebraicConnectivity_mul_sum_sq_le H hv0
    rw [hv1, mul_one] at hH
    rw [hG]
    refine hH.trans_eq (congrArg ((1 / 2 : ℝ) * ·) ?_)
    rw [← Equiv.sum_comp e.symm.toEquiv (fun x₁ ↦ ∑ x₂ : V, if G.Adj x₁ x₂ then
      (u x₁ - u x₂) ^ 2 else 0)]
    refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
    rw [← Equiv.sum_comp e.symm.toEquiv (fun x₂ ↦ if G.Adj (e.symm.toEquiv y₁) x₂ then
      (u (e.symm.toEquiv y₁) - u x₂) ^ 2 else 0)]
    refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
    simp [e.symm.map_rel_iff]

/-- Graph isomorphisms preserve `SimpleGraph.algebraicConnectivity`. -/
theorem Iso.algebraicConnectivity_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.algebraicConnectivity = H.algebraicConnectivity :=
  le_antisymm (algebraicConnectivity_le_of_iso e.symm) (algebraicConnectivity_le_of_iso e)

/-- Fiedler's connectivity theorem: on any nontrivial finite vertex set, `G.algebraicConnectivity`
is strictly positive if and only if `G` is connected. -/
theorem algebraicConnectivity_pos_iff_connected {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) :
    0 < G.algebraicConnectivity ↔ G.Connected := by
  classical
  constructor
  · intro hpos
    by_contra hnc
    obtain ⟨x₀⟩ := (inferInstance : Nonempty V)
    have hnotall : ¬ ∀ y : V, G.Reachable x₀ y := fun hall ↦
      hnc ⟨fun x y ↦ (hall x).symm.trans (hall y)⟩
    push Not at hnotall
    obtain ⟨y₀, hy₀⟩ := hnotall
    let s : Finset V := Finset.univ.filter fun x ↦ G.Reachable x₀ x
    have hx₀_mem : x₀ ∈ s := by simp [s]
    have hy₀_nmem : y₀ ∉ s := by simp [s, hy₀]
    set a : ℝ := (s.card : ℝ)
    set b : ℝ := ((Finset.univ \ s).card : ℝ)
    have hb_pos : 0 < b := Nat.cast_pos.mpr (Finset.card_pos.mpr
      ⟨y₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y₀, hy₀_nmem⟩⟩)
    let u : V → ℝ := fun x ↦ if x ∈ s then b else -a
    have hu0 : ∑ x : V, u x = 0 := by
      rw [← Finset.sum_sdiff (Finset.subset_univ s) (f := u)]
      have h1 : ∑ x ∈ s, u x = a * b := by
        calc
          ∑ x ∈ s, u x = ∑ _x ∈ s, b := Finset.sum_congr rfl fun x hx ↦ by simp [u, hx]
          _ = a * b := by rw [Finset.sum_const, nsmul_eq_mul]
      have h2 : ∑ x ∈ Finset.univ \ s, u x = -(b * a) := by
        calc
          ∑ x ∈ Finset.univ \ s, u x = ∑ _x ∈ Finset.univ \ s, (-a) :=
            Finset.sum_congr rfl fun x hx ↦ by simp [u, (Finset.mem_sdiff.mp hx).2]
          _ = -(b * a) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      rw [h1, h2]; ring
    have hu_sq_pos : 0 < ∑ x : V, u x ^ 2 :=
      Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨x₀, Finset.mem_univ x₀, by
        simp [u, hx₀_mem, sq_pos_of_pos hb_pos]⟩
    have hray0 :
        (1 / 2 : ℝ) * (∑ x : V, ∑ y : V, if G.Adj x y then (u x - u y) ^ 2 else 0) = 0 := by
      have hterm : ∀ x y : V, (if G.Adj x y then (u x - u y) ^ 2 else 0) = 0 := by
        intro x y
        split_ifs with hadj
        · have hiff : x ∈ s ↔ y ∈ s := by
            simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h ↦ h.trans hadj.reachable, fun h ↦ h.trans hadj.symm.reachable⟩
          simp [u, hiff]
        · rfl
      rw [Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ hterm x y, mul_zero]
    have hle := algebraicConnectivity_mul_sum_sq_le G hu0
    rw [hray0] at hle
    linarith [mul_pos hpos hu_sq_pos]
  · intro hconn
    by_contra hnp
    have hzero : G.algebraicConnectivity = 0 :=
      le_antisymm (not_lt.mp hnp) (algebraicConnectivity_nonneg G)
    obtain ⟨u, hu1, hu0, heig⟩ := exists_unit_eigenvector_algebraicConnectivity G
    rw [hzero, zero_smul] at heig
    have hconst := (lapMatrix_mulVec_eq_zero_iff_forall_reachable G).mp heig
    obtain ⟨x₀⟩ := (inferInstance : Nonempty V)
    have hall : ∀ x : V, u x = u x₀ := fun x ↦ hconst x x₀ (hconn x x₀)
    have hsum : (Fintype.card V : ℝ) * u x₀ = 0 := by simpa [hall] using hu0
    have hux₀ : u x₀ = 0 :=
      (mul_eq_zero.mp hsum).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    have hu_zero : ∀ x : V, u x = 0 := fun x ↦ (hall x).trans hux₀
    simp [hu_zero] at hu1

/-- Subgraph monotonicity of `SimpleGraph.algebraicConnectivity`: adding edges can only increase
algebraic connectivity. -/
theorem algebraicConnectivity_mono {V : Type*} [Fintype V] {G H : SimpleGraph V} (h : G ≤ H) :
    G.algebraicConnectivity ≤ H.algebraicConnectivity := by
  classical
  by_cases hsub : Subsingleton V
  · rw [algebraicConnectivity_of_subsingleton G, algebraicConnectivity_of_subsingleton H]
  · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨u, hu1, hu0, heig⟩ := exists_unit_eigenvector_algebraicConnectivity H
    have hG := algebraicConnectivity_mul_sum_sq_le G hu0
    rw [hu1, mul_one] at hG
    have hH : H.algebraicConnectivity =
        (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, if H.Adj x y then (u x - u y) ^ 2 else 0 := by
      rw [← dotProduct_lapMatrix_mulVec_eq, heig, dotProduct_smul, smul_eq_mul]
      have hdot : u ⬝ᵥ u = 1 := by simpa [dotProduct, sq] using hu1
      rw [hdot, mul_one]
    rw [hH]
    refine hG.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
    split_ifs with hGadj hHadj
    · exact le_rfl
    · exact False.elim (hHadj (h hGadj))
    · positivity
    · exact le_rfl

/-- The edgeless graph $\bot$ has algebraic connectivity $0$. -/
@[simp]
theorem algebraicConnectivity_bot {V : Type*} [Fintype V] :
    (⊥ : SimpleGraph V).algebraicConnectivity = 0 := by
  classical
  by_cases hsub : Subsingleton V
  · exact algebraicConnectivity_of_subsingleton _
  · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨u, hu1, _, heig⟩ :=
      exists_unit_eigenvector_algebraicConnectivity (⊥ : SimpleGraph V)
    have hz : (⊥ : SimpleGraph V).lapMatrix ℝ = 0 := by
      ext a b
      simp [lapMatrix, degMatrix, degree_eq_sum_if_adj, Matrix.diagonal_apply]
    rw [hz, Matrix.zero_mulVec] at heig
    exact (smul_eq_zero.mp heig.symm).resolve_right fun h0 ↦ by simp [h0] at hu1

/-- Concrete `[Nontrivial]` positive witness: the complete graph on `Fin 2` has algebraic
connectivity $2$. -/
theorem algebraicConnectivity_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).algebraicConnectivity = 2 := by
  rw [algebraicConnectivity_def]
  have hset :
      {r : ℝ | ∃ u : Fin 2 → ℝ, (∑ x : Fin 2, u x ^ 2) = 1 ∧ (∑ x : Fin 2, u x) = 0 ∧
        r = (1 / 2 : ℝ) * ∑ x : Fin 2, ∑ y : Fin 2,
          if (⊤ : SimpleGraph (Fin 2)).Adj x y then (u x - u y) ^ 2 else 0} = {2} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.sum_univ_two, top_adj, ne_eq,
      not_true_eq_false, ↓reduceIte, zero_add, add_zero]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [h01, h10, not_false_eq_true, ↓reduceIte]
    constructor
    · rintro ⟨u, hu1, hu0, rfl⟩; nlinarith
    · rintro rfl
      refine ⟨![(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹], by simp [inv_pow]; ring, by simp, ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hne : Real.sqrt 2 ≠ 0 := by positivity
      field_simp; linarith
  rw [hset, csInf_singleton]

/-- Concrete `[Nontrivial]` non-connected witness: the edgeless graph on `Fin 2` has algebraic
connectivity $0$. -/
theorem algebraicConnectivity_bot_fin_two :
    (⊥ : SimpleGraph (Fin 2)).algebraicConnectivity = 0 :=
  algebraicConnectivity_bot

end AlgebraicConnectivity
end SimpleGraph

namespace ProbabilityTheory
variable {S : Type*} [Fintype S]
def jumpGenerator (q : S → S → ℝ) (g : S → ℝ) (x : S) : ℝ := ∑ y : S, q x y * (g y - g x)

/-- Definitional expansion of `jumpGenerator`. -/
theorem jumpGenerator_def (q : S → S → ℝ) (g : S → ℝ) :
    jumpGenerator q g = fun x ↦ ∑ y : S, q x y * (g y - g x) := rfl

/-- Pointwise evaluation of `jumpGenerator`. -/
@[simp, grind =] theorem jumpGenerator_apply (q : S → S → ℝ) (g : S → ℝ) (x : S) :
    jumpGenerator q g x = ∑ y : S, q x y * (g y - g x) := rfl

end ProbabilityTheory

section

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


/-!
# Interchange Process, Permutation Laplacians, and Variational Spectral Gaps

Unitary permutation representations, symmetrized permutation Laplacians, uniform-reversible Markov
generators, variational spectral gaps, pair-rate random walk and interchange generators, and
simple-graph Laplacian bridges on finite vertex sets.

## Main declarations

* `constOne`, `setIndicatorEuclidean`, `realToComplexEuclidean`, `permVertexRep`, `permLeftRegRep`,
  `permEvalLift`, `spectrum_sum_permVertexRep_subset`.
* `permVertexLap`, `permLeftRegLap`, `permWeightedVertexLap`, `permWeightedLeftRegLap`,
  `IsMarkovGenerator`, `IsReversibleMarkovGenerator`.
* `markovSpectralGap`, `abs_markovSpectralGap_sub_le`, `exists_unit_eigenvector_markovSpectralGap`,
  `markovSpectralGap_eq_sInf_real`, `markovSpectralGap_permWeightedLeftRegLap_le`.
* `sym2Swap`, `sym2DiffNormSq`, `rwGenerator`, `ipGenerator`, `rwSpectralGap`, `ipSpectralGap`,
  `transpositionRate`, `reducedPairRate`, `permWeightedVertexLap_eq_rwGenerator_reducedPairRate`,
  `ipSpectralGap_le_rwSpectralGap`, `continuous_rwSpectralGap`.
* `SimpleGraph.edgeRate`, `SimpleGraph.rwGenerator`, `SimpleGraph.ipGenerator`,
  `SimpleGraph.rwSpectralGap`, `SimpleGraph.ipSpectralGap`,
  `SimpleGraph.re_inner_neg_rwGenerator_eq_sum_sym2`,
  `SimpleGraph.re_inner_neg_rwGenerator_real_eq_lapMatrix`,
  `SimpleGraph.rwSpectralGap_eq_algebraicConnectivity`,
  `SimpleGraph.rwSpectralGap_pos_iff_connected`.
-/

section
noncomputable section
open scoped ComplexOrder Matrix
namespace ProbabilityTheory

/-! ### Vector embeddings and permutation representations -/

section Vectors
variable {Ω : Type*}

/-- Constant-one vector $\mathbf{1}_\Omega \in \ell^2(\Omega, \mathbb{C})$. -/
def constOne (Ω : Type*) : EuclideanSpace ℂ Ω := WithLp.toLp 2 (fun _ ↦ (1 : ℂ))

@[simp, grind =] theorem constOne_apply (Ω : Type*) (x : Ω) : constOne Ω x = 1 := rfl

theorem constOne_ne_zero [Nonempty Ω] : constOne Ω ≠ 0 := fun h ↦
  let ⟨x⟩ := ‹Nonempty Ω›; by simpa using congr_arg (fun f : EuclideanSpace ℂ Ω ↦ f x) h

/-- Euclidean indicator vector $\mathbf{1}_E \in \ell^2(\Omega, \mathbb{C})$ of $E$. -/
def setIndicatorEuclidean (E : Set Ω) : EuclideanSpace ℂ Ω := WithLp.toLp 2 (E.indicator 1)

@[simp, grind =] theorem setIndicatorEuclidean_apply (E : Set Ω) (x : Ω) :
    setIndicatorEuclidean E x = E.indicator 1 x := rfl

@[simp] theorem setIndicatorEuclidean_univ (Ω : Type*) :
    setIndicatorEuclidean (Set.univ : Set Ω) = constOne Ω := by ext x; simp

theorem setIndicatorEuclidean_singleton [DecidableEq Ω] (y : Ω) :
    setIndicatorEuclidean ({y} : Set Ω) = EuclideanSpace.single y (1 : ℂ) := by
  ext x; by_cases h : x = y <;> simp [h, EuclideanSpace.single]

/-- Real-to-complex embedding $\ell^2(\Omega, \mathbb{R}) \to \ell^2(\Omega, \mathbb{C})$. -/
def realToComplexEuclidean (u : Ω → ℝ) : EuclideanSpace ℂ Ω := WithLp.toLp 2 (fun x ↦ (u x : ℂ))

@[simp, grind =] theorem realToComplexEuclidean_apply (u : Ω → ℝ) (x : Ω) :
    realToComplexEuclidean u x = (u x : ℂ) := rfl

section FintypeVectors
variable [Fintype Ω]
theorem inner_constOne_eq_sum (f : EuclideanSpace ℂ Ω) :
    inner ℂ (constOne Ω) f = ∑ x : Ω, f x := by simp [PiLp.inner_apply]

theorem norm_constOne_sq : ‖constOne Ω‖ ^ 2 = (Fintype.card Ω : ℝ) := by
  simp [EuclideanSpace.norm_sq_eq]

private lemma inner_singleton (y : Ω) (f : EuclideanSpace ℂ Ω) :
    inner ℂ (setIndicatorEuclidean ({y} : Set Ω)) f = f y := by
  classical simp [PiLp.inner_apply, Set.indicator_apply]

theorem norm_realToComplexEuclidean_sq (u : Ω → ℝ) :
    ‖realToComplexEuclidean u‖ ^ 2 = ∑ x : Ω, u x ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Complex.norm_real]

theorem inner_constOne_realToComplexEuclidean (u : Ω → ℝ) :
    inner ℂ (constOne Ω) (realToComplexEuclidean u) = ((∑ x : Ω, u x : ℝ) : ℂ) := by
  simp [inner_constOne_eq_sum]
end FintypeVectors
end Vectors

section PermRep
variable {V : Type*}

/-- Vertex permutation representation $(U_V(\pi) f)(x) = f(\pi^{-1} x)$. -/
def permVertexRep (π : Equiv.Perm V) : Module.End ℂ (EuclideanSpace ℂ V) :=
  ⟨⟨fun f ↦ WithLp.toLp 2 (fun x ↦ f (π⁻¹ x)), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

@[simp, grind =] theorem permVertexRep_apply (π : Equiv.Perm V) (f : EuclideanSpace ℂ V) (x : V) :
    permVertexRep π f x = f (π⁻¹ x) := rfl

@[simp] theorem permVertexRep_one : permVertexRep (1 : Equiv.Perm V) = 1 := by ext f x; rfl

theorem permVertexRep_mul (π τ : Equiv.Perm V) :
    permVertexRep (π * τ) = permVertexRep π * permVertexRep τ := by ext f x; rfl

@[simp] theorem permVertexRep_constOne (π : Equiv.Perm V) :
    permVertexRep π (constOne V) = constOne V := by ext x; simp

/-- Left-regular permutation representation $(V_V(\pi) h)(\sigma) = h(\pi^{-1}\sigma)$. -/
def permLeftRegRep (π : Equiv.Perm V) : Module.End ℂ (EuclideanSpace ℂ (Equiv.Perm V)) :=
  ⟨⟨fun h ↦ WithLp.toLp 2 (fun σ ↦ h (π⁻¹ * σ)), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

@[simp, grind =] theorem permLeftRegRep_apply (π : Equiv.Perm V)
    (h : EuclideanSpace ℂ (Equiv.Perm V)) (σ : Equiv.Perm V) :
    permLeftRegRep π h σ = h (π⁻¹ * σ) := rfl

@[simp] theorem permLeftRegRep_one : permLeftRegRep (1 : Equiv.Perm V) = 1 := by ext h σ; simp

theorem permLeftRegRep_mul (π τ : Equiv.Perm V) :
    permLeftRegRep (π * τ) = permLeftRegRep π * permLeftRegRep τ := by ext h σ; simp [mul_assoc]

@[simp] theorem permLeftRegRep_constOne (π : Equiv.Perm V) :
    permLeftRegRep π (constOne (Equiv.Perm V)) = constOne (Equiv.Perm V) := by ext σ; simp

/-- Coordinate evaluation lift $(T_{V, i} f)(\sigma) = f(\sigma(i))$. -/
def permEvalLift (i : V) : EuclideanSpace ℂ V →ₗ[ℂ] EuclideanSpace ℂ (Equiv.Perm V) :=
  ⟨⟨fun f ↦ WithLp.toLp 2 (fun σ ↦ f (σ i)), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

@[simp, grind =] theorem permEvalLift_apply (i : V) (f : EuclideanSpace ℂ V) (σ : Equiv.Perm V) :
    permEvalLift i f σ = f (σ i) := rfl

@[simp] theorem permEvalLift_constOne (i : V) :
    permEvalLift i (constOne V) = constOne (Equiv.Perm V) := by ext σ; simp

theorem permLeftRegRep_comp_permEvalLift (π : Equiv.Perm V) (i : V) :
    (permLeftRegRep π).comp (permEvalLift i) = (permEvalLift i).comp (permVertexRep π) := by
  ext f σ; simp [Equiv.Perm.mul_apply]

theorem permEvalLift_injective (i : V) : Function.Injective (permEvalLift i) := by
  classical
  intro f g h; ext j
  simpa using congr_arg (fun k : EuclideanSpace ℂ (Equiv.Perm V) ↦ k (Equiv.swap i j)) h

theorem inner_permVertexRep_eq [Fintype V] (π : Equiv.Perm V) (f g : EuclideanSpace ℂ V) :
    inner ℂ (permVertexRep π f) (permVertexRep π g) = inner ℂ f g := by
  simpa [PiLp.inner_apply] using Equiv.sum_comp π⁻¹ (fun x ↦ inner ℂ (f x) (g x))

theorem adjoint_permVertexRep [Fintype V] (π : Equiv.Perm V) :
    LinearMap.adjoint (permVertexRep π) = permVertexRep π⁻¹ :=
  LinearMap.ext fun _ ↦ ext_inner_left ℂ fun f ↦ by
    rw [LinearMap.adjoint_inner_right, ← inner_permVertexRep_eq π⁻¹,
      show permVertexRep π⁻¹ (permVertexRep π f) = f by ext x; simp [Equiv.Perm.inv_def]]

section FintypeDecPermRep
variable [Fintype V] [DecidableEq V]

theorem inner_permLeftRegRep_eq (π : Equiv.Perm V) (f g : EuclideanSpace ℂ (Equiv.Perm V)) :
    inner ℂ (permLeftRegRep π f) (permLeftRegRep π g) = inner ℂ f g := by
  simpa [PiLp.inner_apply] using Equiv.sum_comp (Equiv.mulLeft π⁻¹) (fun σ ↦ inner ℂ (f σ) (g σ))

theorem adjoint_permLeftRegRep (π : Equiv.Perm V) :
    LinearMap.adjoint (permLeftRegRep π) = permLeftRegRep π⁻¹ :=
  LinearMap.ext fun _ ↦ ext_inner_left ℂ fun f ↦ by
    rw [LinearMap.adjoint_inner_right, ← inner_permLeftRegRep_eq π⁻¹,
      show permLeftRegRep π⁻¹ (permLeftRegRep π f) = f by ext σ; simp]

theorem permVertexRep_comp_adjoint_permEvalLift (π : Equiv.Perm V) (i : V) :
    (permVertexRep π).comp (LinearMap.adjoint (permEvalLift i)) =
      (LinearMap.adjoint (permEvalLift i)).comp (permLeftRegRep π) := by
  have h := congr_arg LinearMap.adjoint (permLeftRegRep_comp_permEvalLift π⁻¹ i)
  rw [LinearMap.adjoint_comp, LinearMap.adjoint_comp, adjoint_permLeftRegRep,
    adjoint_permVertexRep, inv_inv] at h; exact h.symm

theorem adjoint_permEvalLift_apply_eq_inner (i j : V) (h : EuclideanSpace ℂ (Equiv.Perm V)) :
    LinearMap.adjoint (permEvalLift i) h j =
      inner ℂ (permEvalLift i (setIndicatorEuclidean ({j} : Set V))) h := by
  rw [← inner_singleton j, LinearMap.adjoint_inner_right]

theorem adjoint_permEvalLift_apply (i j : V) (h : EuclideanSpace ℂ (Equiv.Perm V)) :
    LinearMap.adjoint (permEvalLift i) h j =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm V ↦ σ i = j), h σ := by
  rw [adjoint_permEvalLift_apply_eq_inner, PiLp.inner_apply, Finset.sum_filter]
  exact Finset.sum_congr rfl fun σ _ ↦ by by_cases hσ : σ i = j <;> simp [hσ]

private lemma card_perm_eval_eq (i j : V) :
    (Finset.univ.filter (fun σ : Equiv.Perm V ↦ σ i = j)).card =
      (Fintype.card V - 1).factorial := by
  have h1 : (Finset.univ.filter (fun σ : Equiv.Perm V ↦ σ i = j)).card =
      (Finset.univ.filter (fun σ : Equiv.Perm V ↦ σ i = i)).card :=
    Finset.card_bij (fun σ _ ↦ Equiv.swap i j * σ) (fun _ h ↦ by simp_all [Equiv.Perm.mul_apply])
      (fun _ _ _ _ h ↦ mul_left_cancel h)
      (fun τ h ↦ ⟨Equiv.swap i j * τ, by simp_all [Equiv.Perm.mul_apply], by simp [← mul_assoc]⟩)
  have h2 : (Finset.univ.filter (fun σ : Equiv.Perm V ↦ σ i = i)).card =
      Fintype.card (Equiv.Perm {x : V // x ≠ i}) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun (σ : Equiv.Perm V) hσ ↦ σ.subtypePerm fun x ↦ by
        have h : σ i = i := (Finset.mem_filter.mp hσ).2
        exact ⟨fun h1 h2 ↦ h1 (by rw [h2, h]), fun h1 h2 ↦ h1 (σ.injective (h2.trans h.symm))⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun σ₁ h₁ σ₂ h₂ h ↦ Equiv.ext fun x ↦ if hx : x = i then
        hx ▸ (Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm
        else by simpa using congr_arg Subtype.val (Equiv.congr_fun h ⟨x, hx⟩))
      (fun τ _ ↦ ⟨Equiv.Perm.ofSubtype τ, by simp [Equiv.Perm.ofSubtype_apply_of_not_mem],
        by ext ⟨x, hx⟩; simp⟩)
  rw [h1, h2, Fintype.card_perm, Fintype.card_subtype_compl, Fintype.card_subtype_eq]

theorem adjoint_permEvalLift_constOne (i : V) :
    LinearMap.adjoint (permEvalLift i) (constOne (Equiv.Perm V)) =
      ((Fintype.card V - 1).factorial : ℂ) • constOne V := by
  ext j; simp [adjoint_permEvalLift_apply, card_perm_eval_eq]

theorem adjoint_permEvalLift_comp_self (i : V) :
    (LinearMap.adjoint (permEvalLift i)).comp (permEvalLift i) =
      ((Fintype.card V - 1).factorial : ℂ) • LinearMap.id := by
  ext f j; simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    PiLp.smul_apply, smul_eq_mul, adjoint_permEvalLift_apply, permEvalLift_apply]
  rw [Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]]; simp [card_perm_eval_eq]

/-- Eigenvalue lifting from $\sum_\pi z(\pi) U_V(\pi)$ to $\sum_\pi z(\pi) V_V(\pi)$. -/
theorem hasEigenvalue_sum_permLeftRegRep_of_permVertexRep [Nonempty V] (z : Equiv.Perm V → ℂ)
    {μ : ℂ} (hμ : (∑ π : Equiv.Perm V, z π • permVertexRep π).HasEigenvalue μ) :
    (∑ π : Equiv.Perm V, z π • permLeftRegRep π).HasEigenvalue μ := by
  obtain ⟨i⟩ := ‹Nonempty V›; obtain ⟨f, hf⟩ := hμ.exists_hasEigenvector
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := permEvalLift i f) ⟨?_, fun h0 ↦
    hf.2 (permEvalLift_injective i (h0.trans (map_zero _).symm))⟩
  rw [Module.End.mem_eigenspace_iff, ← map_smul, ← hf.apply_eq_smul]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  exact Finset.sum_congr rfl fun π _ ↦ congr_arg (z π • ·)
    (LinearMap.congr_fun (permLeftRegRep_comp_permEvalLift π i) f)

/-- Spectrum inclusion $\sigma(\sum_\pi z(\pi) U_V(\pi)) \subseteq \sigma(\sum_\pi z(\pi)
V_V(\pi))$ on nonempty finite $V$. -/
theorem spectrum_sum_permVertexRep_subset [Nonempty V] (z : Equiv.Perm V → ℂ) :
    spectrum ℂ (∑ π : Equiv.Perm V, z π • permVertexRep π) ⊆
      spectrum ℂ (∑ π : Equiv.Perm V, z π • permLeftRegRep π) := fun _ hμ ↦
  Module.End.hasEigenvalue_iff_mem_spectrum.mp <|
    hasEigenvalue_sum_permLeftRegRep_of_permVertexRep z
      (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hμ)
end FintypeDecPermRep
end PermRep

/-! ### Permutation Laplacians and reversible Markov generators -/

section PermLap
variable {V : Type*}

/-- Symmetrized vertex permutation Laplacian $\Delta_{V, \pi}$. -/
def permVertexLap (π : Equiv.Perm V) : Module.End ℂ (EuclideanSpace ℂ V) :=
  -1 + (1 / 2 : ℂ) • permVertexRep π + (1 / 2 : ℂ) • permVertexRep π⁻¹

@[simp, grind =] theorem permVertexLap_apply (π : Equiv.Perm V) (f : EuclideanSpace ℂ V) (x : V) :
    permVertexLap π f x = -f x + (1 / 2 : ℂ) * f (π⁻¹ x) + (1 / 2 : ℂ) * f (π x) := by
  simp [permVertexLap, Equiv.Perm.inv_def]

@[simp] theorem permVertexLap_one : permVertexLap (1 : Equiv.Perm V) = 0 := by
  ext f x; rw [permVertexLap_apply, inv_one]; simp only [Equiv.Perm.coe_one, id_eq,
    LinearMap.zero_apply, PiLp.zero_apply]; ring

@[simp] theorem permVertexLap_constOne (π : Equiv.Perm V) :
    permVertexLap π (constOne V) = 0 := by ext x; simp; ring

theorem permVertexLap_swap [DecidableEq V] (u v : V) :
    permVertexLap (Equiv.swap u v) = permVertexRep (Equiv.swap u v) - 1 := by
  ext f x; simp [Equiv.Perm.inv_def, Equiv.symm_swap]; ring

/-- Symmetrized left-regular permutation Laplacian $\widehat{\Delta}_{V, \pi}$. -/
def permLeftRegLap (π : Equiv.Perm V) : Module.End ℂ (EuclideanSpace ℂ (Equiv.Perm V)) :=
  -1 + (1 / 2 : ℂ) • permLeftRegRep π + (1 / 2 : ℂ) • permLeftRegRep π⁻¹

@[simp, grind =] theorem permLeftRegLap_apply (π : Equiv.Perm V)
    (h : EuclideanSpace ℂ (Equiv.Perm V)) (σ : Equiv.Perm V) :
    permLeftRegLap π h σ = -h σ + (1 / 2 : ℂ) * h (π⁻¹ * σ) + (1 / 2 : ℂ) * h (π * σ) := by
  simp [permLeftRegLap]

@[simp] theorem permLeftRegLap_one : permLeftRegLap (1 : Equiv.Perm V) = 0 := by ext h σ; simp; ring

@[simp] theorem permLeftRegLap_constOne (π : Equiv.Perm V) :
    permLeftRegLap π (constOne (Equiv.Perm V)) = 0 := by ext σ; simp; ring

theorem permLeftRegLap_swap [DecidableEq V] (u v : V) :
    permLeftRegLap (Equiv.swap u v) = permLeftRegRep (Equiv.swap u v) - 1 := by
  ext h σ; simp [Equiv.swap_inv]; ring

private lemma isSymmetric_sum_real_smul {Ω ι : Type*} [Fintype Ω] (s : Finset ι) (r : ι → ℝ)
    (A : ι → Module.End ℂ (EuclideanSpace ℂ Ω)) (hA : ∀ i ∈ s, (A i).IsSymmetric) :
    (∑ i ∈ s, (r i : ℂ) • A i).IsSymmetric := fun f g ↦ by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal]
  exact Finset.sum_congr rfl fun i hi ↦ congr_arg ((r i : ℂ) * ·) (hA i hi f g)

theorem neg_permVertexLap_eq_half_adjoint_comp [Fintype V] (π : Equiv.Perm V) :
    -permVertexLap π =
      (1 / 2 : ℂ) • (LinearMap.adjoint (1 - permVertexRep π) * (1 - permVertexRep π)) := by
  rw [map_sub, LinearMap.adjoint_one, adjoint_permVertexRep]; ext f x
  simp [mul_apply_eq_comp, Equiv.Perm.inv_def]; ring

theorem isSymmetric_permVertexLap [Fintype V] (π : Equiv.Perm V) :
    (permVertexLap π).IsSymmetric := fun f g ↦ by
  rw [← LinearMap.adjoint_inner_right, show LinearMap.adjoint (permVertexLap π) = permVertexLap π by
    simp only [permVertexLap, map_add, map_neg, LinearMap.adjoint_one, map_smulₛₗ,
      starRingEnd_apply, star_div₀, star_one, star_ofNat, adjoint_permVertexRep, inv_inv]; abel]

theorem inner_permVertexLap_im_eq_zero [Fintype V] (π : Equiv.Perm V) (f : EuclideanSpace ℂ V) :
    (inner ℂ f (permVertexLap π f)).im = 0 := by
  have h := congr_arg Complex.im
    ((inner_conj_symm (permVertexLap π f) f).trans (isSymmetric_permVertexLap π f f))
  simp only [Complex.conj_im] at h; linarith

theorem re_inner_neg_permVertexLap_eq_half_sum [Fintype V] (π : Equiv.Perm V)
    (f : EuclideanSpace ℂ V) :
    (inner ℂ f (-permVertexLap π f)).re = (1 / 2 : ℝ) * ∑ x : V, ‖f x - f (π⁻¹ x)‖ ^ 2 := by
  rw [show -permVertexLap π f = (-permVertexLap π) f from rfl,
    neg_permVertexLap_eq_half_adjoint_comp, LinearMap.smul_apply, Module.End.mul_apply,
    inner_smul_right, LinearMap.adjoint_inner_right,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul,
    inner_self_eq_norm_sq_to_K]
  simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re,
    EuclideanSpace.norm_sq_eq]; rfl

theorem re_inner_neg_permVertexLap_nonneg [Fintype V] (π : Equiv.Perm V)
    (f : EuclideanSpace ℂ V) : 0 ≤ (inner ℂ f (-permVertexLap π f)).re := by
  rw [re_inner_neg_permVertexLap_eq_half_sum]; positivity

/-- Weighted vertex permutation Laplacian $\Delta_V(r) = \sum_\pi r(\pi) \Delta_{V, \pi}$. -/
def permWeightedVertexLap [Fintype V] (r : Equiv.Perm V → ℝ) :
    Module.End ℂ (EuclideanSpace ℂ V) := by
  classical exact ∑ π : Equiv.Perm V, (r π : ℂ) • permVertexLap π

theorem permWeightedVertexLap_eq_sum [Fintype V] [DecidableEq V] (r : Equiv.Perm V → ℝ) :
    permWeightedVertexLap r = ∑ π : Equiv.Perm V, (r π : ℂ) • permVertexLap π :=
  Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

@[simp, grind =] theorem permWeightedVertexLap_apply [Fintype V] [DecidableEq V]
    (r : Equiv.Perm V → ℝ) (f : EuclideanSpace ℂ V) (x : V) :
    permWeightedVertexLap r f x = ∑ π : Equiv.Perm V,
      (r π : ℂ) * (-f x + (1 / 2 : ℂ) * f (π⁻¹ x) + (1 / 2 : ℂ) * f (π x)) := by
  simp only [permWeightedVertexLap_eq_sum, LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
    LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, permVertexLap_apply]

@[simp] theorem permWeightedVertexLap_constOne [Fintype V] (r : Equiv.Perm V → ℝ) :
    permWeightedVertexLap r (constOne V) = 0 := by classical rw [permWeightedVertexLap_eq_sum]; simp

theorem isSymmetric_permWeightedVertexLap [Fintype V] (r : Equiv.Perm V → ℝ) :
    (permWeightedVertexLap r).IsSymmetric := by
  classical rw [permWeightedVertexLap_eq_sum]
  exact isSymmetric_sum_real_smul _ r _ fun π _ ↦ isSymmetric_permVertexLap π

/-- Weighted left-regular permutation Laplacian $\widehat{\Delta}_V(r)$. -/
def permWeightedLeftRegLap [Fintype V] (r : Equiv.Perm V → ℝ) :
    Module.End ℂ (EuclideanSpace ℂ (Equiv.Perm V)) := by
  classical exact ∑ π : Equiv.Perm V, (r π : ℂ) • permLeftRegLap π

theorem permWeightedLeftRegLap_eq_sum [Fintype V] [DecidableEq V] (r : Equiv.Perm V → ℝ) :
    permWeightedLeftRegLap r = ∑ π : Equiv.Perm V, (r π : ℂ) • permLeftRegLap π :=
  Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

@[simp, grind =] theorem permWeightedLeftRegLap_apply [Fintype V] [DecidableEq V]
    (r : Equiv.Perm V → ℝ) (h : EuclideanSpace ℂ (Equiv.Perm V)) (σ : Equiv.Perm V) :
    permWeightedLeftRegLap r h σ = ∑ π : Equiv.Perm V,
      (r π : ℂ) * (-h σ + (1 / 2 : ℂ) * h (π⁻¹ * σ) + (1 / 2 : ℂ) * h (π * σ)) := by
  simp only [permWeightedLeftRegLap_eq_sum, LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
    LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, permLeftRegLap_apply]

@[simp] theorem permWeightedLeftRegLap_constOne [Fintype V] (r : Equiv.Perm V → ℝ) :
    permWeightedLeftRegLap r (constOne (Equiv.Perm V)) = 0 := by
  classical rw [permWeightedLeftRegLap_eq_sum]; simp

theorem permWeightedLeftRegLap_comp_permEvalLift [Fintype V] (r : Equiv.Perm V → ℝ) (i : V) :
    (permWeightedLeftRegLap r).comp (permEvalLift i) =
      (permEvalLift i).comp (permWeightedVertexLap r) := by
  classical
  ext f σ; simp [permWeightedLeftRegLap_apply, permWeightedVertexLap_apply, Equiv.Perm.mul_apply]

section FintypeDecPermLap
variable [Fintype V] [DecidableEq V]

theorem neg_permLeftRegLap_eq_half_adjoint_comp (π : Equiv.Perm V) :
    -permLeftRegLap π =
      (1 / 2 : ℂ) • (LinearMap.adjoint (1 - permLeftRegRep π) * (1 - permLeftRegRep π)) := by
  rw [map_sub, LinearMap.adjoint_one, adjoint_permLeftRegRep]; ext h σ
  simp [mul_apply_eq_comp]; ring

theorem isSymmetric_permLeftRegLap (π : Equiv.Perm V) :
    (permLeftRegLap π).IsSymmetric := fun f g ↦ by
  rw [← LinearMap.adjoint_inner_right,
    show LinearMap.adjoint (permLeftRegLap π) = permLeftRegLap π by
      simp only [permLeftRegLap, map_add, map_neg, LinearMap.adjoint_one, map_smulₛₗ,
        starRingEnd_apply, star_div₀, star_one, star_ofNat, adjoint_permLeftRegRep, inv_inv]; abel]

theorem inner_permLeftRegLap_im_eq_zero (π : Equiv.Perm V)
    (h : EuclideanSpace ℂ (Equiv.Perm V)) : (inner ℂ h (permLeftRegLap π h)).im = 0 := by
  have hi := congr_arg Complex.im
    ((inner_conj_symm (permLeftRegLap π h) h).trans (isSymmetric_permLeftRegLap π h h))
  simp only [Complex.conj_im] at hi; linarith

theorem re_inner_neg_permLeftRegLap_eq_half_sum (π : Equiv.Perm V)
    (h : EuclideanSpace ℂ (Equiv.Perm V)) :
    (inner ℂ h (-permLeftRegLap π h)).re =
      (1 / 2 : ℝ) * ∑ σ : Equiv.Perm V, ‖h σ - h (π⁻¹ * σ)‖ ^ 2 := by
  rw [show -permLeftRegLap π h = (-permLeftRegLap π) h from rfl,
    neg_permLeftRegLap_eq_half_adjoint_comp, LinearMap.smul_apply, Module.End.mul_apply,
    inner_smul_right, LinearMap.adjoint_inner_right,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul,
    inner_self_eq_norm_sq_to_K]
  simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re,
    EuclideanSpace.norm_sq_eq]; rfl

theorem re_inner_neg_permLeftRegLap_nonneg (π : Equiv.Perm V)
    (h : EuclideanSpace ℂ (Equiv.Perm V)) : 0 ≤ (inner ℂ h (-permLeftRegLap π h)).re := by
  rw [re_inner_neg_permLeftRegLap_eq_half_sum]; positivity

theorem isSymmetric_permWeightedLeftRegLap (r : Equiv.Perm V → ℝ) :
    (permWeightedLeftRegLap r).IsSymmetric := by
  rw [permWeightedLeftRegLap_eq_sum]
  exact isSymmetric_sum_real_smul _ r _ fun π _ ↦ isSymmetric_permLeftRegLap π

theorem permWeightedVertexLap_comp_adjoint_permEvalLift (r : Equiv.Perm V → ℝ) (i : V) :
    (permWeightedVertexLap r).comp (LinearMap.adjoint (permEvalLift i)) =
      (LinearMap.adjoint (permEvalLift i)).comp (permWeightedLeftRegLap r) := by
  have h := congr_arg LinearMap.adjoint (permWeightedLeftRegLap_comp_permEvalLift r i)
  rw [LinearMap.adjoint_comp, LinearMap.adjoint_comp,
    (isSymmetric_permWeightedLeftRegLap r).adjoint_eq,
    (isSymmetric_permWeightedVertexLap r).adjoint_eq] at h; exact h.symm
end FintypeDecPermLap
end PermLap

section MarkovGenerator
variable {Ω : Type*}

/-- Markov generator predicate: $A \mathbf{1}_\Omega = 0$ and nonnegative real off-diagonals. -/
def IsMarkovGenerator (A : Module.End ℂ (EuclideanSpace ℂ Ω)) : Prop :=
  A (constOne Ω) = 0 ∧ ∀ x y : Ω, x ≠ y →
    (A (setIndicatorEuclidean ({y} : Set Ω)) x).im = 0 ∧
    0 ≤ (A (setIndicatorEuclidean ({y} : Set Ω)) x).re

@[simp, grind =] theorem isMarkovGenerator_iff {A : Module.End ℂ (EuclideanSpace ℂ Ω)} :
    IsMarkovGenerator A ↔ A (constOne Ω) = 0 ∧ ∀ x y : Ω, x ≠ y →
      (A (setIndicatorEuclidean ({y} : Set Ω)) x).im = 0 ∧
      0 ≤ (A (setIndicatorEuclidean ({y} : Set Ω)) x).re := Iff.rfl

theorem isMarkovGenerator_iff_single [DecidableEq Ω] {A : Module.End ℂ (EuclideanSpace ℂ Ω)} :
    IsMarkovGenerator A ↔ A (constOne Ω) = 0 ∧ ∀ x y : Ω, x ≠ y →
      (A (EuclideanSpace.single y (1 : ℂ)) x).im = 0 ∧
      0 ≤ (A (EuclideanSpace.single y (1 : ℂ)) x).re := by
  simp_rw [isMarkovGenerator_iff, setIndicatorEuclidean_singleton]

theorem isMarkovGenerator_zero : IsMarkovGenerator (0 : Module.End ℂ (EuclideanSpace ℂ Ω)) :=
  ⟨by simp, fun _ _ _ ↦ by simp⟩

theorem IsMarkovGenerator.map_constOne {A : Module.End ℂ (EuclideanSpace ℂ Ω)}
    (hA : IsMarkovGenerator A) : A (constOne Ω) = 0 := hA.1

theorem IsMarkovGenerator.add {A B : Module.End ℂ (EuclideanSpace ℂ Ω)}
    (hA : IsMarkovGenerator A) (hB : IsMarkovGenerator B) : IsMarkovGenerator (A + B) :=
  ⟨by simp [hA.1, hB.1], fun x y hxy ↦
    by simp [(hA.2 x y hxy).1, (hB.2 x y hxy).1, add_nonneg (hA.2 x y hxy).2 (hB.2 x y hxy).2]⟩

theorem IsMarkovGenerator.smul {A : Module.End ℂ (EuclideanSpace ℂ Ω)}
    (hA : IsMarkovGenerator A) {c : ℝ} (hc : 0 ≤ c) : IsMarkovGenerator ((c : ℂ) • A) :=
  ⟨by simp [hA.1], fun x y hxy ↦ by simp [(hA.2 x y hxy).1, mul_nonneg hc (hA.2 x y hxy).2]⟩

/-- A uniform-reversible Markov generator is a symmetric Markov generator. -/
def IsReversibleMarkovGenerator [Fintype Ω] (A : Module.End ℂ (EuclideanSpace ℂ Ω)) : Prop :=
  IsMarkovGenerator A ∧ A.IsSymmetric

@[simp, grind =] theorem isReversibleMarkovGenerator_iff [Fintype Ω]
    {A : Module.End ℂ (EuclideanSpace ℂ Ω)} :
    IsReversibleMarkovGenerator A ↔ IsMarkovGenerator A ∧ A.IsSymmetric := Iff.rfl

theorem isReversibleMarkovGenerator_zero [Fintype Ω] :
    IsReversibleMarkovGenerator (0 : Module.End ℂ (EuclideanSpace ℂ Ω)) :=
  ⟨isMarkovGenerator_zero, fun _ _ ↦ by simp⟩

theorem IsReversibleMarkovGenerator.isMarkovGenerator [Fintype Ω]
    {A : Module.End ℂ (EuclideanSpace ℂ Ω)} (hA : IsReversibleMarkovGenerator A) :
    IsMarkovGenerator A := hA.1

theorem IsReversibleMarkovGenerator.isSymmetric [Fintype Ω]
    {A : Module.End ℂ (EuclideanSpace ℂ Ω)} (hA : IsReversibleMarkovGenerator A) :
    A.IsSymmetric := hA.2

theorem IsReversibleMarkovGenerator.map_constOne [Fintype Ω]
    {A : Module.End ℂ (EuclideanSpace ℂ Ω)} (hA : IsReversibleMarkovGenerator A) :
    A (constOne Ω) = 0 := hA.1.1

theorem IsReversibleMarkovGenerator.add [Fintype Ω] {A B : Module.End ℂ (EuclideanSpace ℂ Ω)}
    (hA : IsReversibleMarkovGenerator A) (hB : IsReversibleMarkovGenerator B) :
    IsReversibleMarkovGenerator (A + B) :=
  ⟨hA.1.add hB.1, fun f g ↦ by simp [inner_add_left, inner_add_right, hA.2 f g, hB.2 f g]⟩

theorem IsReversibleMarkovGenerator.smul [Fintype Ω] {A : Module.End ℂ (EuclideanSpace ℂ Ω)}
    (hA : IsReversibleMarkovGenerator A) {c : ℝ} (hc : 0 ≤ c) :
    IsReversibleMarkovGenerator ((c : ℂ) • A) :=
  ⟨hA.1.smul hc, fun f g ↦ by
    simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      hA.2 f g]⟩

theorem isReversibleMarkovGenerator_permVertexLap {V : Type*} [Fintype V] (π : Equiv.Perm V) :
    IsReversibleMarkovGenerator (permVertexLap π) := by
  refine ⟨⟨permVertexLap_constOne π, fun x y hxy ↦ ?_⟩, isSymmetric_permVertexLap π⟩
  simp only [permVertexLap_apply, setIndicatorEuclidean_apply,
    Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hxy), neg_zero, zero_add]
  by_cases h1 : π.symm x = y <;> by_cases h2 : π x = y <;> simp [h1, h2]

theorem isReversibleMarkovGenerator_permLeftRegLap {V : Type*} [Fintype V] [DecidableEq V]
    (π : Equiv.Perm V) : IsReversibleMarkovGenerator (permLeftRegLap π) := by
  refine ⟨⟨permLeftRegLap_constOne π, fun σ τ hστ ↦ ?_⟩, isSymmetric_permLeftRegLap π⟩
  simp only [permLeftRegLap_apply, setIndicatorEuclidean_apply,
    Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hστ), neg_zero, zero_add]
  by_cases h1 : π⁻¹ * σ = τ <;> by_cases h2 : π * σ = τ <;> simp [h1, h2]

theorem isReversibleMarkovGenerator_permWeightedVertexLap {V : Type*} [Fintype V]
    {r : Equiv.Perm V → ℝ} (hr : ∀ π, 0 ≤ r π) :
    IsReversibleMarkovGenerator (permWeightedVertexLap r) := by
  classical
  rw [permWeightedVertexLap_eq_sum]
  exact Finset.sum_induction _ IsReversibleMarkovGenerator (fun _ _ ha hb ↦ ha.add hb)
    isReversibleMarkovGenerator_zero fun π _ ↦
      (isReversibleMarkovGenerator_permVertexLap π).smul (hr π)

theorem isReversibleMarkovGenerator_permWeightedLeftRegLap {V : Type*} [Fintype V] [DecidableEq V]
    {r : Equiv.Perm V → ℝ} (hr : ∀ π, 0 ≤ r π) :
    IsReversibleMarkovGenerator (permWeightedLeftRegLap r) := by
  rw [permWeightedLeftRegLap_eq_sum]
  exact Finset.sum_induction _ IsReversibleMarkovGenerator (fun _ _ ha hb ↦ ha.add hb)
    isReversibleMarkovGenerator_zero fun π _ ↦
      (isReversibleMarkovGenerator_permLeftRegLap π).smul (hr π)

/-- Positive witness on `Fin 2`: the swap vertex Laplacian is a nonzero reversible generator. -/
theorem exists_isReversibleMarkovGenerator_nontrivial :
    ∃ A : Module.End ℂ (EuclideanSpace ℂ (Fin 2)), A ≠ 0 ∧ IsReversibleMarkovGenerator A :=
  ⟨permVertexLap (Equiv.swap (0 : Fin 2) 1), fun h ↦ by
    simpa using congr_arg (fun T : Module.End ℂ (EuclideanSpace ℂ (Fin 2)) ↦
      T (setIndicatorEuclidean ({0} : Set (Fin 2))) 0) h,
    isReversibleMarkovGenerator_permVertexLap _⟩

/-- Negative witness on `Fin 2`: the identity operator is not a Markov generator. -/
theorem not_isMarkovGenerator_one_fin2 :
    ¬ IsMarkovGenerator (1 : Module.End ℂ (EuclideanSpace ℂ (Fin 2))) := fun h ↦
  constOne_ne_zero (Ω := Fin 2) (by simpa using h.1)

/-- Non-symmetric witness on `Fin 3`: $U_{\mathrm{Fin}\,3}(\sigma) - I$ is non-reversible. -/
theorem exists_isMarkovGenerator_not_reversible_fin3 :
    ∃ A : Module.End ℂ (EuclideanSpace ℂ (Fin 3)),
      IsMarkovGenerator A ∧ ¬ IsReversibleMarkovGenerator A := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  refine ⟨permVertexRep σ - 1, ⟨by ext x; simp, fun x y hxy ↦ ?_⟩, fun hrev ↦ ?_⟩
  · simp only [LinearMap.sub_apply, one_apply_eq_self, PiLp.sub_apply, permVertexRep_apply,
      setIndicatorEuclidean_apply, Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hxy),
      sub_zero]
    by_cases h1 : σ.symm x = y <;> simp [h1, Pi.single_eq_of_ne hxy]
  · have hsym := hrev.2 (setIndicatorEuclidean ({0} : Set (Fin 3)))
      (setIndicatorEuclidean ({1} : Set (Fin 3)))
    rw [← inner_conj_symm, inner_singleton, inner_singleton] at hsym
    simp [show σ.symm (1 : Fin 3) = 0 by decide, show σ.symm (0 : Fin 3) = 2 by decide] at hsym
end MarkovGenerator

/-! ### Variational spectral gap calculus -/

section SpectralGap
variable {Ω : Type*} [Fintype Ω]

/-- Variational spectral gap $\gamma(A) = \inf\{\mathrm{Re}\,\langle f, -A f \rangle :
\|f\| = 1,\; \langle \mathbf{1}_\Omega, f \rangle = 0\}$. -/
def markovSpectralGap (A : Module.End ℂ (EuclideanSpace ℂ Ω)) : ℝ :=
  sInf ((fun f ↦ (inner ℂ f (-A f)).re) ''
    {f : EuclideanSpace ℂ Ω | ‖f‖ = 1 ∧ inner ℂ (constOne Ω) f = 0})

theorem markovSpectralGap_def (A : Module.End ℂ (EuclideanSpace ℂ Ω)) :
    markovSpectralGap A = sInf ((fun f ↦ (inner ℂ f (-A f)).re) ''
      {f : EuclideanSpace ℂ Ω | ‖f‖ = 1 ∧ inner ℂ (constOne Ω) f = 0}) := rfl

private lemma orthSphere_empty [Subsingleton Ω] :
    {f : EuclideanSpace ℂ Ω | ‖f‖ = 1 ∧ inner ℂ (constOne Ω) f = 0} = ∅ := by
  ext f; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hf ho
  have hz : f = 0 := by
    ext x; rw [inner_constOne_eq_sum] at ho
    simpa [Finset.sum_eq_single x (fun y _ hy ↦ absurd (Subsingleton.elim y x) hy)
      (fun h ↦ absurd (Finset.mem_univ x) h)] using ho
  simp [hz] at hf

private lemma orthSphere_nonempty [Nontrivial Ω] :
    {f : EuclideanSpace ℂ Ω | ‖f‖ = 1 ∧ inner ℂ (constOne Ω) f = 0}.Nonempty := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne Ω
  let g := setIndicatorEuclidean ({a} : Set Ω) - setIndicatorEuclidean ({b} : Set Ω)
  have hne : g ≠ 0 := fun h ↦ by simpa [g, hab] using congr_arg (fun f : EuclideanSpace ℂ Ω ↦ f a) h
  refine ⟨((‖g‖⁻¹ : ℝ) : ℂ) • g, by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg g)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)],
    by rw [inner_smul_right, show inner ℂ (constOne Ω) g = 0 by
      simp [g, inner_sub_right, inner_constOne_eq_sum, Set.indicator_apply], mul_zero]⟩

private lemma abs_re_inner_neg_le (A : Module.End ℂ (EuclideanSpace ℂ Ω))
    (f : EuclideanSpace ℂ Ω) :
    |(inner ℂ f (-A f)).re| ≤ ‖LinearMap.toContinuousLinearMap A‖ * ‖f‖ ^ 2 := by
  calc |(inner ℂ f (-A f)).re| ≤ ‖inner ℂ f (-A f)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖f‖ * ‖-A f‖ := norm_inner_le_norm f (-A f)
    _ ≤ ‖f‖ * (‖LinearMap.toContinuousLinearMap A‖ * ‖f‖) := by
        rw [norm_neg]; exact mul_le_mul_of_nonneg_left
          ((LinearMap.toContinuousLinearMap A).le_opNorm f) (norm_nonneg f)
    _ = ‖LinearMap.toContinuousLinearMap A‖ * ‖f‖ ^ 2 := by ring

private lemma bddBelow_rayleigh (A : Module.End ℂ (EuclideanSpace ℂ Ω)) :
    BddBelow ((fun f ↦ (inner ℂ f (-A f)).re) ''
      {f : EuclideanSpace ℂ Ω | ‖f‖ = 1 ∧ inner ℂ (constOne Ω) f = 0}) :=
  ⟨-‖LinearMap.toContinuousLinearMap A‖, fun _ ⟨f, ⟨hf, _⟩, hrfl⟩ ↦ hrfl ▸
    neg_le_of_abs_le (by simpa [hf] using abs_re_inner_neg_le A f)⟩

private lemma re_inner_scale (A : Module.End ℂ (EuclideanSpace ℂ Ω)) (c : ℝ)
    (f : EuclideanSpace ℂ Ω) :
    (inner ℂ ((c : ℂ) • f) (-A ((c : ℂ) • f))).re = c ^ 2 * (inner ℂ f (-A f)).re := by
  simp only [map_smul, ← smul_neg, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  rw [← mul_assoc, ← Complex.ofReal_mul, ← sq, Complex.re_ofReal_mul]

theorem markovSpectralGap_of_subsingleton [Subsingleton Ω]
    (A : Module.End ℂ (EuclideanSpace ℂ Ω)) : markovSpectralGap A = 0 := by
  simp [markovSpectralGap, orthSphere_empty]

@[simp] theorem markovSpectralGap_zero :
    markovSpectralGap (0 : Module.End ℂ (EuclideanSpace ℂ Ω)) = 0 := by
  rcases subsingleton_or_nontrivial Ω with _ | _
  · exact markovSpectralGap_of_subsingleton 0
  · obtain ⟨f, hf⟩ := orthSphere_nonempty (Ω := Ω)
    refine le_antisymm ?_ (le_csInf ((orthSphere_nonempty (Ω := Ω)).image _)
      (by rintro _ ⟨_, _, rfl⟩; simp))
    rw [markovSpectralGap]; simpa using csInf_le (bddBelow_rayleigh 0) ⟨f, hf, rfl⟩

theorem markovSpectralGap_nonneg {A : Module.End ℂ (EuclideanSpace ℂ Ω)}
    (hA : ∀ f : EuclideanSpace ℂ Ω, 0 ≤ (inner ℂ f (-A f)).re) : 0 ≤ markovSpectralGap A := by
  rcases subsingleton_or_nontrivial Ω with _ | _
  · rw [markovSpectralGap_of_subsingleton]
  · exact le_csInf ((orthSphere_nonempty (Ω := Ω)).image _) (by rintro _ ⟨f, _, rfl⟩; exact hA f)

theorem markovSpectralGap_le_of_norm_eq_one (A : Module.End ℂ (EuclideanSpace ℂ Ω))
    {f : EuclideanSpace ℂ Ω} (hf : ‖f‖ = 1) (horth : inner ℂ (constOne Ω) f = 0) :
    markovSpectralGap A ≤ (inner ℂ f (-A f)).re :=
  csInf_le (bddBelow_rayleigh A) ⟨f, ⟨hf, horth⟩, rfl⟩

theorem markovSpectralGap_mul_norm_sq_le (A : Module.End ℂ (EuclideanSpace ℂ Ω))
    {f : EuclideanSpace ℂ Ω} (horth : inner ℂ (constOne Ω) f = 0) :
    markovSpectralGap A * ‖f‖ ^ 2 ≤ (inner ℂ f (-A f)).re := by
  by_cases hf : f = 0
  · simp [hf]
  · have hp : 0 < ‖f‖ := norm_pos_iff.mpr hf
    have hle := markovSpectralGap_le_of_norm_eq_one A (f := ((‖f‖⁻¹ : ℝ) : ℂ) • f) (by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
        inv_mul_cancel₀ hp.ne']) (by rw [inner_smul_right, horth, mul_zero])
    rw [re_inner_scale, inv_pow] at hle; have hsq : 0 < ‖f‖ ^ 2 := sq_pos_of_pos hp
    simpa [mul_right_comm, inv_mul_cancel₀ hsq.ne'] using mul_le_mul_of_nonneg_right hle hsq.le

theorem markovSpectralGap_mono {A₁ A₂ : Module.End ℂ (EuclideanSpace ℂ Ω)}
    (h : ∀ f : EuclideanSpace ℂ Ω, inner ℂ (constOne Ω) f = 0 →
      (inner ℂ f (-A₁ f)).re ≤ (inner ℂ f (-A₂ f)).re) :
    markovSpectralGap A₁ ≤ markovSpectralGap A₂ := by
  rcases subsingleton_or_nontrivial Ω with _ | _
  · simp [markovSpectralGap_of_subsingleton]
  · exact le_csInf ((orthSphere_nonempty (Ω := Ω)).image _) fun _ ⟨f, ⟨hf, ho⟩, hr⟩ ↦
      hr ▸ (markovSpectralGap_le_of_norm_eq_one A₁ hf ho).trans (h f ho)

/-- Operator-norm Lipschitz bound $|\gamma(A_1) - \gamma(A_2)| \le \|A_1 - A_2\|_{\mathrm{op}}$. -/
theorem abs_markovSpectralGap_sub_le (A₁ A₂ : Module.End ℂ (EuclideanSpace ℂ Ω)) :
    |markovSpectralGap A₁ - markovSpectralGap A₂| ≤
      ‖LinearMap.toContinuousLinearMap (A₁ - A₂)‖ := by
  rcases subsingleton_or_nontrivial Ω with _ | _
  · simp [markovSpectralGap_of_subsingleton]
  · have hb : ∀ B₁ B₂ : Module.End ℂ (EuclideanSpace ℂ Ω),
        markovSpectralGap B₁ - markovSpectralGap B₂ ≤
          ‖LinearMap.toContinuousLinearMap (B₁ - B₂)‖ := fun B₁ B₂ ↦ by
      suffices markovSpectralGap B₁ - ‖LinearMap.toContinuousLinearMap (B₁ - B₂)‖ ≤
          markovSpectralGap B₂ by linarith
      refine le_csInf ((orthSphere_nonempty (Ω := Ω)).image _) fun _ ⟨f, ⟨hf, ho⟩, r⟩ ↦ ?_
      subst r; have hle := markovSpectralGap_le_of_norm_eq_one B₁ hf ho
      have hd := abs_re_inner_neg_le (B₁ - B₂) f; rw [hf, one_pow, mul_one] at hd
      rw [show -(B₁ - B₂) f = -B₁ f - (-B₂ f) by simp [sub_eq_add_neg, add_comm],
        inner_sub_right, Complex.sub_re] at hd; linarith [(abs_le.mp hd).2]
    have hn : ‖LinearMap.toContinuousLinearMap (A₂ - A₁)‖ =
        ‖LinearMap.toContinuousLinearMap (A₁ - A₂)‖ := by
      rw [show LinearMap.toContinuousLinearMap (A₂ - A₁) =
        -LinearMap.toContinuousLinearMap (A₁ - A₂) by ext f; simp, norm_neg]
    exact abs_le.mpr ⟨by linarith [hb A₂ A₁], hb A₁ A₂⟩

/-- Self-adjoint spectral attainment on $\mathbf{1}_\Omega^\perp$ when $|\Omega| \ge 2$. -/
theorem exists_unit_eigenvector_markovSpectralGap [Nontrivial Ω]
    {A : Module.End ℂ (EuclideanSpace ℂ Ω)} (hA : A.IsSymmetric) (hA1 : A (constOne Ω) = 0) :
    ∃ f : EuclideanSpace ℂ Ω,
      ‖f‖ = 1 ∧ inner ℂ (constOne Ω) f = 0 ∧ (-A) f = (markovSpectralGap A : ℂ) • f := by
  let K : Submodule ℂ (EuclideanSpace ℂ Ω) := (ℂ ∙ constOne Ω)ᗮ
  have hmK : ∀ f : EuclideanSpace ℂ Ω, f ∈ K ↔ inner ℂ (constOne Ω) f = 0 := fun f ↦ by
    simp [K, Submodule.mem_orthogonal_singleton_iff_inner_right]
  let T : Module.End ℂ K := (-A).restrict fun f hf ↦ by
    rw [hmK] at hf ⊢
    rw [LinearMap.neg_apply, inner_neg_right, ← hA (constOne Ω) f, hA1, inner_zero_left, neg_zero]
  have hT : T.IsSymmetric := fun x y ↦ by
    change inner ℂ (-A (x : EuclideanSpace ℂ Ω)) (y : EuclideanSpace ℂ Ω) =
      inner ℂ (x : EuclideanSpace ℂ Ω) (-A (y : EuclideanSpace ℂ Ω))
    rw [inner_neg_left, inner_neg_right, hA]
  obtain ⟨f₀, hf₀_n, hf₀_o⟩ := orthSphere_nonempty (Ω := Ω)
  have : Nontrivial K := ⟨⟨⟨f₀, (hmK f₀).mpr hf₀_o⟩, 0, fun h ↦ by
    have : f₀ = 0 := congr_arg Subtype.val h; simp [this] at hf₀_n⟩⟩
  set n := Module.finrank ℂ K
  let b := hT.eigenvectorBasis (n := n) rfl; let ev := hT.eigenvalues (n := n) rfl
  let imin : Fin n := ⟨n - 1, Nat.sub_lt Module.finrank_pos zero_lt_one⟩
  have hray_ge : ∀ x : K, ev imin * ‖(x : EuclideanSpace ℂ Ω)‖ ^ 2 ≤
      (inner ℂ (x : EuclideanSpace ℂ Ω) (-A (x : EuclideanSpace ℂ Ω))).re := fun x ↦ by
    have hre : (inner ℂ x (T x)).re = ∑ i : Fin n, ev i * ‖inner ℂ (b i) x‖ ^ 2 := by
      have hTx : inner ℂ x (T x) = ∑ i : Fin n, (ev i : ℂ) * (‖inner ℂ (b i) x‖ ^ 2 : ℝ) := by
        conv_lhs => arg 3; rw [← b.sum_repr' x]
        rw [map_sum, inner_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, hT.apply_eigenvectorBasis rfl i, inner_smul_right, inner_smul_right,
          ← inner_conj_symm (b i) x, mul_left_comm, ← Complex.normSq_eq_conj_mul_self,
          Complex.normSq_eq_norm_sq, Complex.norm_conj]; rfl
      rw [hTx, Complex.re_sum]; exact Finset.sum_congr rfl fun i _ ↦ by norm_cast
    change ev imin * ‖x‖ ^ 2 ≤ (inner ℂ x (T x)).re
    rw [hre, ← b.sum_sq_norm_inner_right x, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      (hT.eigenvalues_antitone rfl (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.2))) (sq_nonneg _)
  let v : EuclideanSpace ℂ Ω := (b imin : EuclideanSpace ℂ Ω)
  have hvn : ‖v‖ = 1 := b.orthonormal.1 imin
  have hve : (-A) v = (ev imin : ℂ) • v :=
    congr_arg Subtype.val (hT.apply_eigenvectorBasis rfl imin)
  have hgap : markovSpectralGap A = ev imin := le_antisymm
    ((markovSpectralGap_le_of_norm_eq_one A hvn ((hmK v).mp (b imin).2)).trans_eq <| by
      rw [show -A v = (-A) v from rfl, hve, inner_smul_right,
        inner_self_eq_norm_sq_to_K, hvn]; simp)
    (le_csInf ((orthSphere_nonempty (Ω := Ω)).image _) fun _ ⟨f, ⟨hf, ho⟩, hrfl⟩ ↦
      hrfl ▸ by simpa [hf] using hray_ge ⟨f, (hmK f).mpr ho⟩)
  exact ⟨v, hvn, (hmK v).mp (b imin).2, by rwa [hgap]⟩

theorem isLeast_markovSpectralGap [Nontrivial Ω] {A : Module.End ℂ (EuclideanSpace ℂ Ω)}
    (hA : A.IsSymmetric) (hA1 : A (constOne Ω) = 0) :
    IsLeast ((fun f ↦ (inner ℂ f (-A f)).re) ''
      {f : EuclideanSpace ℂ Ω | ‖f‖ = 1 ∧ inner ℂ (constOne Ω) f = 0}) (markovSpectralGap A) := by
  obtain ⟨f, hf, ho, heig⟩ := exists_unit_eigenvector_markovSpectralGap hA hA1
  refine ⟨⟨f, ⟨hf, ho⟩, by
    dsimp only; rw [show -A f = (-A) f from rfl, heig, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hf]; simp⟩,
    fun _ ⟨g, ⟨hg, hgo⟩, hr⟩ ↦ hr ▸ markovSpectralGap_le_of_norm_eq_one A hg hgo⟩

/-- Real Rayleigh reduction for operators preserving real-valued vectors. -/
theorem markovSpectralGap_eq_sInf_real {A : Module.End ℂ (EuclideanSpace ℂ Ω)}
    (hreal : ∀ u : Ω → ℝ, ∀ x : Ω, (A (realToComplexEuclidean u) x).im = 0) :
    markovSpectralGap A =
      sInf ((fun u : Ω → ℝ ↦
        (inner ℂ (realToComplexEuclidean u) (-A (realToComplexEuclidean u))).re) ''
        {u : Ω → ℝ | (∑ x : Ω, u x ^ 2) = 1 ∧ (∑ x : Ω, u x) = 0}) := by
  set S_R := {u : Ω → ℝ | (∑ x : Ω, u x ^ 2) = 1 ∧ (∑ x : Ω, u x) = 0}
  set g_R := fun u : Ω → ℝ ↦
    (inner ℂ (realToComplexEuclidean u) (-A (realToComplexEuclidean u))).re
  have hsub : g_R '' S_R ⊆ (fun f ↦ (inner ℂ f (-A f)).re) ''
      {f : EuclideanSpace ℂ Ω | ‖f‖ = 1 ∧ inner ℂ (constOne Ω) f = 0} := by
    rintro _ ⟨u, ⟨hu, hs⟩, rfl⟩
    refine ⟨realToComplexEuclidean u,
      ⟨?_, by simp [inner_constOne_realToComplexEuclidean, hs]⟩, rfl⟩
    have := norm_realToComplexEuclidean_sq u; nlinarith [norm_nonneg (realToComplexEuclidean u)]
  rcases subsingleton_or_nontrivial Ω with _ | _
  · rw [markovSpectralGap_of_subsingleton,
      Set.subset_empty_iff.mp (hsub.trans (by simp [orthSphere_empty])), Real.sInf_empty]
  · classical
    have hS_ne : S_R.Nonempty := by
      obtain ⟨a, b, hab⟩ := exists_pair_ne Ω
      refine ⟨fun x ↦ ((if x = a then (1 : ℝ) else 0) - if x = b then 1 else 0) / √2, ?_,
        by simp [← Finset.sum_div, Finset.sum_sub_distrib]⟩
      simp only [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← Finset.sum_div, sub_sq,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_ite, mul_zero,
        mul_one, hab.symm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; norm_num
    have him : ∀ u v : Ω → ℝ,
        (inner ℂ (realToComplexEuclidean u) (A (realToComplexEuclidean v))).im = 0 := fun u v ↦ by
      rw [PiLp.inner_apply, Complex.im_sum]; exact Finset.sum_eq_zero fun x _ ↦ by simp [hreal v x]
    have hsc : ∀ u : Ω → ℝ, (∑ x : Ω, u x) = 0 → sInf (g_R '' S_R) * (∑ x : Ω, u x ^ 2) ≤ g_R u :=
      fun u hu ↦ by
      by_cases h0 : (∑ x : Ω, u x ^ 2) = 0
      · have huz : u = 0 := funext fun x ↦ sq_eq_zero_iff.mp <|
          (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ sq_nonneg (u y)).mp h0 x (Finset.mem_univ x)
        simp [h0, g_R, show realToComplexEuclidean u = 0 by ext x; simp [huz]]
      · have hp : 0 < ∑ x : Ω, u x ^ 2 :=
          lt_of_le_of_ne (Finset.sum_nonneg fun x _ ↦ sq_nonneg _) (Ne.symm h0)
        have hle : sInf (g_R '' S_R) ≤ g_R ((Real.sqrt (∑ x : Ω, u x ^ 2))⁻¹ • u) :=
          csInf_le ((bddBelow_rayleigh A).mono hsub) ⟨_, ⟨by
            simp [mul_pow, ← Finset.mul_sum, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne'],
            by simp [← Finset.mul_sum, hu]⟩, rfl⟩
        rw [show g_R ((Real.sqrt (∑ x : Ω, u x ^ 2))⁻¹ • u) = (∑ x : Ω, u x ^ 2)⁻¹ * g_R u by
          dsimp only [g_R]; rw [show realToComplexEuclidean ((Real.sqrt (∑ x : Ω, u x ^ 2))⁻¹ • u) =
            (((Real.sqrt (∑ x : Ω, u x ^ 2))⁻¹ : ℝ) : ℂ) • realToComplexEuclidean u by ext x; simp,
            re_inner_scale, inv_pow, Real.sq_sqrt hp.le]] at hle
        simpa [mul_right_comm, inv_mul_cancel₀ hp.ne'] using mul_le_mul_of_nonneg_right hle hp.le
    refine le_antisymm (csInf_le_csInf (bddBelow_rayleigh A) (hS_ne.image g_R) hsub)
      (le_csInf ((orthSphere_nonempty (Ω := Ω)).image _) fun _ ⟨f, ⟨hf, ho⟩, r⟩ ↦ r ▸ ?_)
    let u : Ω → ℝ := fun x ↦ (f x).re; let v : Ω → ℝ := fun x ↦ (f x).im
    have hus : ∑ x : Ω, u x = 0 := by
      have := congr_arg Complex.re (inner_constOne_eq_sum f ▸ ho); rwa [Complex.re_sum] at this
    have hvs : ∑ x : Ω, v x = 0 := by
      have := congr_arg Complex.im (inner_constOne_eq_sum f ▸ ho); rwa [Complex.im_sum] at this
    have hns : (∑ x : Ω, u x ^ 2) + (∑ x : Ω, v x ^ 2) = 1 := by
      have h1 : ‖f‖ ^ 2 = 1 := by rw [hf, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at h1
      simp_rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq] at h1
      rwa [← Finset.sum_add_distrib]
    have hrs : (inner ℂ f (-A f)).re = g_R u + g_R v := by
      conv_lhs => rw [show f = realToComplexEuclidean u + Complex.I • realToComplexEuclidean v by
        ext x; simp [u, v, mul_comm Complex.I, Complex.re_add_im]]
      simp only [map_add, map_smul, neg_add, ← smul_neg, inner_add_left, inner_add_right,
        inner_smul_left, inner_smul_right, Complex.conj_I, mul_add, Complex.add_re, g_R,
        inner_neg_right, Complex.mul_re, Complex.I_re, Complex.I_im, him, neg_zero, zero_mul,
        mul_zero, sub_zero, add_zero, neg_neg, one_mul, Complex.neg_re, Complex.neg_im,
        ← mul_assoc, mul_neg, Complex.I_mul_I]; ring
    dsimp only; rw [hrs]; linarith [hsc u hus, hsc v hvs, show sInf (g_R '' S_R) *
      ((∑ x : Ω, u x ^ 2) + (∑ x : Ω, v x ^ 2)) = sInf (g_R '' S_R) by rw [hns, mul_one]]

/-- Spectral-gap contraction: $\gamma(\widehat{\Delta}_V(r)) \le \gamma(\Delta_V(r))$. -/
theorem markovSpectralGap_permWeightedLeftRegLap_le {V : Type*} [Fintype V] [DecidableEq V]
    (r : Equiv.Perm V → ℝ) :
    markovSpectralGap (permWeightedLeftRegLap r) ≤
      markovSpectralGap (permWeightedVertexLap r) := by
  rcases subsingleton_or_nontrivial V with _ | _
  · rw [markovSpectralGap_of_subsingleton, markovSpectralGap_of_subsingleton]
  · obtain ⟨i⟩ := ‹Nontrivial V›.to_nonempty
    let c : ℝ := ((Fintype.card V - 1).factorial : ℝ)
    have hil : ∀ g₁ g₂ : EuclideanSpace ℂ V,
        inner ℂ (permEvalLift i g₁) (permEvalLift i g₂) = (c : ℂ) * inner ℂ g₁ g₂ := fun g₁ g₂ ↦ by
      rw [← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply,
        adjoint_permEvalLift_comp_self i, LinearMap.smul_apply, LinearMap.id_apply,
        inner_smul_right]; simp [c]
    refine le_csInf ((orthSphere_nonempty (Ω := V)).image _) fun _ ⟨f, ⟨hf, ho⟩, hr⟩ ↦ hr ▸ ?_
    have hh_orth : inner ℂ (constOne (Equiv.Perm V)) (permEvalLift i f) = 0 := by
      rw [← LinearMap.adjoint_inner_left, adjoint_permEvalLift_constOne i, inner_smul_left, ho,
        mul_zero]
    have hle := markovSpectralGap_mul_norm_sq_le (permWeightedLeftRegLap r) hh_orth
    have hnorm : ‖permEvalLift i f‖ ^ 2 = c := by
      have hre := congr_arg Complex.re (hil f f)
      simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, Complex.ofReal_re, hf, one_pow, mul_one] at hre; exact hre
    rw [hnorm, show permWeightedLeftRegLap r (permEvalLift i f) = permEvalLift i
        (permWeightedVertexLap r f) from LinearMap.congr_fun
        (permWeightedLeftRegLap_comp_permEvalLift r i) f,
      ← map_neg, hil, Complex.re_ofReal_mul, mul_comm] at hle
    exact le_of_mul_le_mul_left hle (Nat.cast_pos.mpr (Nat.factorial_pos _))

private lemma markovSpectralGap_eq_of_equiv {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (e : Ω₁ ≃ Ω₂) {A₁ : Module.End ℂ (EuclideanSpace ℂ Ω₁)}
    {A₂ : Module.End ℂ (EuclideanSpace ℂ Ω₂)}
    (h : ∀ f : EuclideanSpace ℂ Ω₁,
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e (A₁ f) =
        A₂ (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e f)) :
    markovSpectralGap A₁ = markovSpectralGap A₂ := by
  let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  have hU1 : U (constOne Ω₁) = constOne Ω₂ := by ext y; simp [U]
  rw [markovSpectralGap, markovSpectralGap]; congr 1; ext r; constructor
  · rintro ⟨f, ⟨hf, ho⟩, rfl⟩
    exact ⟨U f, ⟨by simpa using hf, by rw [← hU1, U.inner_map_map, ho]⟩,
      by dsimp only; rw [← h f, ← map_neg, U.inner_map_map]⟩
  · rintro ⟨g, ⟨hg, ho⟩, rfl⟩
    exact ⟨U.symm g, ⟨by simpa using hg, by rw [← U.inner_map_map, hU1, U.apply_symm_apply, ho]⟩,
      by dsimp only; rw [← U.inner_map_map, map_neg, h (U.symm g), U.apply_symm_apply]⟩
end SpectralGap

/-! ### Pair-rate random walk and interchange generators -/

section PairRate
variable {V : Type*}

/-- The transposition associated with an unordered pair $e \in \mathrm{Sym}^2(V)$. -/
def sym2Swap (e : Sym2 V) : Equiv.Perm V := by
  classical exact Sym2.lift ⟨Equiv.swap, Equiv.swap_comm⟩ e

@[simp, grind =] theorem sym2Swap_mk [DecidableEq V] (u v : V) :
    sym2Swap s(u, v) = Equiv.swap u v := by
  unfold sym2Swap; rw [Sym2.lift_mk]; ext x; simp only [Equiv.swap_apply_def]
  by_cases h1 : x = u <;> by_cases h2 : x = v <;> simp [h1, h2]

@[simp] theorem sym2Swap_inv (e : Sym2 V) : (sym2Swap e)⁻¹ = sym2Swap e := by
  classical induction e using Sym2.ind with | _ u v => simp [sym2Swap_mk]

theorem sym2Swap_of_isDiag {e : Sym2 V} (he : e.IsDiag) : sym2Swap e = 1 := by
  classical
  rw [← Sym2.diag_diagElem he]; change sym2Swap s(_, _) = 1; rw [sym2Swap_mk, Equiv.swap_self]; rfl

/-- Squared difference $|f(u) - f(v)|^2$ on an unordered pair $e = \{u, v\}$. -/
def sym2DiffNormSq (f : EuclideanSpace ℂ V) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v ↦ ‖f u - f v‖ ^ 2, fun u v ↦ by dsimp only; rw [norm_sub_rev]⟩ e

@[simp, grind =] theorem sym2DiffNormSq_mk (f : EuclideanSpace ℂ V) (u v : V) :
    sym2DiffNormSq f s(u, v) = ‖f u - f v‖ ^ 2 := rfl

theorem sym2DiffNormSq_nonneg (f : EuclideanSpace ℂ V) (e : Sym2 V) :
    0 ≤ sym2DiffNormSq f e := by induction e using Sym2.ind with | _ u v => exact sq_nonneg _

theorem sym2DiffNormSq_of_isDiag (f : EuclideanSpace ℂ V) {e : Sym2 V} (he : e.IsDiag) :
    sym2DiffNormSq f e = 0 := by
  rw [← Sym2.diag_diagElem he]; change sym2DiffNormSq f s(_, _) = 0; simp

section FintypePairRate
variable [Fintype V]

/-- Single-particle random walk generator $\Delta_V(q)$. -/
def rwGenerator (q : Sym2 V → ℝ) : Module.End ℂ (EuclideanSpace ℂ V) :=
  ∑ e : Sym2 V, (q e : ℂ) • permVertexLap (sym2Swap e)

theorem rwGenerator_def (q : Sym2 V → ℝ) :
    rwGenerator q = ∑ e : Sym2 V, (q e : ℂ) • permVertexLap (sym2Swap e) := rfl

theorem rwGenerator_eq_sum [DecidableEq V] (q : Sym2 V → ℝ) :
    rwGenerator q =
      ∑ e ∈ Finset.univ.filter (fun e : Sym2 V ↦ ¬ e.IsDiag),
        (q e : ℂ) • permVertexLap (sym2Swap e) := by
  rw [rwGenerator_def]; symm
  exact Finset.sum_subset (Finset.filter_subset _ _) fun e _ he ↦ by
    simp [sym2Swap_of_isDiag (by simpa using he : e.IsDiag)]

@[simp] theorem rwGenerator_constOne (q : Sym2 V → ℝ) : rwGenerator q (constOne V) = 0 := by
  simp [rwGenerator_def]

/-- Multi-particle interchange process generator $\widehat{\Delta}_V(q)$. -/
def ipGenerator (q : Sym2 V → ℝ) : Module.End ℂ (EuclideanSpace ℂ (Equiv.Perm V)) :=
  ∑ e : Sym2 V, (q e : ℂ) • permLeftRegLap (sym2Swap e)

theorem ipGenerator_def (q : Sym2 V → ℝ) :
    ipGenerator q = ∑ e : Sym2 V, (q e : ℂ) • permLeftRegLap (sym2Swap e) := rfl

theorem ipGenerator_eq_sum [DecidableEq V] (q : Sym2 V → ℝ) :
    ipGenerator q =
      ∑ e ∈ Finset.univ.filter (fun e : Sym2 V ↦ ¬ e.IsDiag),
        (q e : ℂ) • permLeftRegLap (sym2Swap e) := by
  rw [ipGenerator_def]; symm
  exact Finset.sum_subset (Finset.filter_subset _ _) fun e _ he ↦ by
    simp [sym2Swap_of_isDiag (by simpa using he : e.IsDiag)]

@[simp] theorem ipGenerator_constOne (q : Sym2 V → ℝ) :
    ipGenerator q (constOne (Equiv.Perm V)) = 0 := by
  simp [ipGenerator_def]

/-- Random walk spectral gap $\gamma^{\mathrm{RW}}(q) = \gamma(\Delta_V(q))$. -/
def rwSpectralGap (q : Sym2 V → ℝ) : ℝ := markovSpectralGap (rwGenerator q)

theorem rwSpectralGap_def (q : Sym2 V → ℝ) :
    rwSpectralGap q = markovSpectralGap (rwGenerator q) := rfl

/-- Interchange process spectral gap $\gamma^{\mathrm{IP}}(q) = \gamma(\widehat{\Delta}_V(q))$. -/
def ipSpectralGap (q : Sym2 V → ℝ) : ℝ := by
  classical exact markovSpectralGap (ipGenerator q)

theorem ipSpectralGap_def [DecidableEq V] (q : Sym2 V → ℝ) :
    ipSpectralGap q = markovSpectralGap (ipGenerator q) :=
  congrArg (fun inst ↦ @markovSpectralGap _ inst (ipGenerator q)) (Subsingleton.elim _ _)

/-- Permutation weight supported on transpositions matching pair rates $q$. -/
def transpositionRate (q : Sym2 V → ℝ) (π : Equiv.Perm V) : ℝ := by
  classical exact ∑ e ∈ Finset.univ.filter (fun e : Sym2 V ↦ ¬ e.IsDiag ∧ sym2Swap e = π), q e

theorem transpositionRate_nonneg {q : Sym2 V → ℝ} (hq : ∀ e : Sym2 V, ¬ e.IsDiag → 0 ≤ q e)
    (π : Equiv.Perm V) : 0 ≤ transpositionRate q π := by
  classical exact Finset.sum_nonneg fun e he ↦ hq e (Finset.mem_filter.mp he).2.1

private lemma sum_sym2_eq_sum_perm_transpositionRate {E : Type*} [AddCommGroup E] [Module ℂ E]
    [DecidableEq V] (q : Sym2 V → ℝ) (F : Equiv.Perm V → E) (hF1 : F 1 = 0) :
    ∑ e : Sym2 V, (q e : ℂ) • F (sym2Swap e) =
      ∑ π : Equiv.Perm V, (transpositionRate q π : ℂ) • F π := by
  have h1 : ∀ π : Equiv.Perm V, (transpositionRate q π : ℂ) • F π =
      ∑ e ∈ (Finset.univ.filter (fun e : Sym2 V ↦ ¬ e.IsDiag)).filter (fun e ↦ sym2Swap e = π),
        (q e : ℂ) • F (sym2Swap e) := fun π ↦ by
    rw [show transpositionRate q π = ∑ e ∈ (Finset.univ.filter
        (fun e : Sym2 V ↦ ¬ e.IsDiag)).filter (fun e ↦ sym2Swap e = π), q e from
        Finset.sum_congr (by ext e; simp [and_comm]) fun _ _ ↦ rfl,
      Complex.ofReal_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun e he ↦ by rw [(Finset.mem_filter.mp he).2]
  simp_rw [h1]; rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)]; symm
  exact Finset.sum_subset (Finset.filter_subset _ _) fun e _ he ↦ by
    simp [sym2Swap_of_isDiag (by simpa using he : e.IsDiag), hF1]

theorem rwGenerator_eq_permWeightedVertexLap (q : Sym2 V → ℝ) :
    rwGenerator q = permWeightedVertexLap (transpositionRate q) := by
  classical
  rw [rwGenerator_def, permWeightedVertexLap_eq_sum]
  exact sum_sym2_eq_sum_perm_transpositionRate q permVertexLap permVertexLap_one

theorem ipGenerator_eq_permWeightedLeftRegLap (q : Sym2 V → ℝ) :
    ipGenerator q = permWeightedLeftRegLap (transpositionRate q) := by
  classical
  rw [ipGenerator_def, permWeightedLeftRegLap_eq_sum]
  exact sum_sym2_eq_sum_perm_transpositionRate q permLeftRegLap permLeftRegLap_one

theorem isSymmetric_rwGenerator (q : Sym2 V → ℝ) : (rwGenerator q).IsSymmetric :=
  rwGenerator_eq_permWeightedVertexLap q ▸ isSymmetric_permWeightedVertexLap (transpositionRate q)

theorem isSymmetric_ipGenerator [DecidableEq V] (q : Sym2 V → ℝ) : (ipGenerator q).IsSymmetric :=
  ipGenerator_eq_permWeightedLeftRegLap q ▸ isSymmetric_permWeightedLeftRegLap (transpositionRate q)

theorem ipGenerator_comp_permEvalLift (q : Sym2 V → ℝ) (i : V) :
    (ipGenerator q).comp (permEvalLift i) = (permEvalLift i).comp (rwGenerator q) := by
  rw [ipGenerator_eq_permWeightedLeftRegLap, rwGenerator_eq_permWeightedVertexLap]
  exact permWeightedLeftRegLap_comp_permEvalLift (transpositionRate q) i

theorem rwGenerator_comp_adjoint_permEvalLift [DecidableEq V] (q : Sym2 V → ℝ) (i : V) :
    (rwGenerator q).comp (LinearMap.adjoint (permEvalLift i)) =
      (LinearMap.adjoint (permEvalLift i)).comp (ipGenerator q) := by
  rw [rwGenerator_eq_permWeightedVertexLap, ipGenerator_eq_permWeightedLeftRegLap]
  exact permWeightedVertexLap_comp_adjoint_permEvalLift (transpositionRate q) i

theorem isReversibleMarkovGenerator_rwGenerator {q : Sym2 V → ℝ}
    (hq : ∀ e : Sym2 V, ¬ e.IsDiag → 0 ≤ q e) : IsReversibleMarkovGenerator (rwGenerator q) :=
  rwGenerator_eq_permWeightedVertexLap q ▸
    isReversibleMarkovGenerator_permWeightedVertexLap (transpositionRate_nonneg hq)

theorem isReversibleMarkovGenerator_ipGenerator [DecidableEq V] {q : Sym2 V → ℝ}
    (hq : ∀ e : Sym2 V, ¬ e.IsDiag → 0 ≤ q e) : IsReversibleMarkovGenerator (ipGenerator q) :=
  ipGenerator_eq_permWeightedLeftRegLap q ▸
    isReversibleMarkovGenerator_permWeightedLeftRegLap (transpositionRate_nonneg hq)

theorem rwGenerator_apply (q : Sym2 V → ℝ) (f : EuclideanSpace ℂ V) (i : V) :
    rwGenerator q f i = ∑ j : V, (q s(i, j) : ℂ) * (f j - f i) := by
  classical
  rw [rwGenerator, LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
    ← Finset.sum_fiberwise_of_maps_to (g := fun e : Sym2 V ↦ sym2Swap e i)
      (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [show ∀ e : Sym2 V, ((q e : ℂ) • permVertexLap (sym2Swap e)) f i =
      (q e : ℂ) * (f (sym2Swap e i) - f i) from fun e ↦ by
    simp only [LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, permVertexLap_apply,
      sym2Swap_inv]; ring]
  by_cases hji : j = i
  · subst hji; rw [sub_self, mul_zero]
    exact Finset.sum_eq_zero fun e he ↦ by rw [(Finset.mem_filter.mp he).2, sub_self, mul_zero]
  · rw [show Finset.univ.filter (fun e : Sym2 V ↦ sym2Swap e i = j) = {s(i, j)} by
      ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      induction e using Sym2.ind with
      | _ u v =>
        rw [sym2Swap_mk]; constructor
        · intro heq; by_cases hu : i = u
          · subst hu; rw [Equiv.swap_apply_left] at heq; subst heq; rfl
          · by_cases hv : i = v
            · subst hv; rw [Equiv.swap_apply_right] at heq; subst heq; exact Sym2.eq_swap
            · exact absurd (by simpa [Equiv.swap_apply_of_ne_of_ne hu hv] using heq.symm) hji
        · intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp,
      Finset.sum_singleton, sym2Swap_mk, Equiv.swap_apply_left]

/-- Agreement of the real restriction of `rwGenerator q` with `ProbabilityTheory.jumpGenerator`. -/
theorem rwGenerator_realToComplexEuclidean_apply (q : Sym2 V → ℝ) (u : V → ℝ) (x : V) :
    rwGenerator q (realToComplexEuclidean u) x =
      (jumpGenerator (fun a b ↦ q s(a, b)) u x : ℂ) := by
  simp [rwGenerator_apply, jumpGenerator_apply]

/-- Reduced pair rate $q_r(\{i, j\})$. -/
def reducedPairRate (r : Equiv.Perm V → ℝ) (e : Sym2 V) : ℝ := by
  classical exact Sym2.lift ⟨fun i j ↦ (1 / 2 : ℝ) *
    ((∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm V ↦ π i = j), r π) +
     (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm V ↦ π j = i), r π)),
    fun _ _ ↦ by dsimp only; ring⟩ e

theorem reducedPairRate_mk_eq_sum [DecidableEq V] (r : Equiv.Perm V → ℝ) (i j : V) :
    reducedPairRate r s(i, j) = (1 / 2 : ℝ) *
      ((∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm V ↦ π i = j), r π) +
       (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm V ↦ π j = i), r π)) := by
  unfold reducedPairRate; rw [Sym2.lift_mk]; dsimp only
  congr 2 <;> exact Finset.sum_congr (by ext π; simp) fun _ _ ↦ rfl

/-- Exact pair-rate reduction: $\Delta_V(r) = \Delta_V(q_r)$. -/
theorem permWeightedVertexLap_eq_rwGenerator_reducedPairRate (r : Equiv.Perm V → ℝ) :
    permWeightedVertexLap r = rwGenerator (reducedPairRate r) := by
  classical
  ext f i; rw [permWeightedVertexLap_apply, rwGenerator_apply]
  have hfib : ∀ g : Equiv.Perm V → V, ∑ π : Equiv.Perm V, (r π : ℂ) * (f (g π) - f i) =
      ∑ j : V, (∑ π ∈ Finset.univ.filter (fun π ↦ g π = j), (r π : ℂ)) * (f j - f i) := fun g ↦ by
    rw [← Finset.sum_fiberwise_of_maps_to (g := g) (fun _ _ ↦ Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun π hπ ↦ by rw [(Finset.mem_filter.mp hπ).2]
  rw [show ∑ π : Equiv.Perm V,
        (r π : ℂ) * (-f i + (1 / 2 : ℂ) * f (π⁻¹ i) + (1 / 2 : ℂ) * f (π i)) =
      (1 / 2 : ℂ) * (∑ π : Equiv.Perm V, (r π : ℂ) * (f (π i) - f i)) +
      (1 / 2 : ℂ) * (∑ π : Equiv.Perm V, (r π : ℂ) * (f (π⁻¹ i) - f i)) by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    hfib (· i), hfib (·⁻¹ i), Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show Finset.univ.filter (fun π : Equiv.Perm V ↦ π⁻¹ i = j) =
      Finset.univ.filter (fun π : Equiv.Perm V ↦ π j = i) by
    ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.inv_def]
    exact (Equiv.symm_apply_eq π).trans eq_comm, reducedPairRate_mk_eq_sum]; push_cast; ring

theorem re_inner_neg_permVertexLap_sym2Swap (e : Sym2 V) (f : EuclideanSpace ℂ V) :
    (inner ℂ f (-permVertexLap (sym2Swap e) f)).re = sym2DiffNormSq f e := by
  classical
  rw [re_inner_neg_permVertexLap_eq_half_sum, sym2Swap_inv]
  induction e using Sym2.ind with
  | _ u v =>
    by_cases huv : u = v
    · subst huv; simp
    · rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset V)) (fun x _ hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          simp [sym2Swap_mk, Equiv.swap_apply_of_ne_of_ne hx.1 hx.2]),
        Finset.sum_pair huv]; simp [sym2Swap_mk, norm_sub_rev (f v) (f u)]; ring

theorem re_inner_neg_rwGenerator_eq_sum_sym2 (q : Sym2 V → ℝ) (f : EuclideanSpace ℂ V) :
    (inner ℂ f (-rwGenerator q f)).re = ∑ e : Sym2 V, q e * sym2DiffNormSq f e := by
  simp only [rwGenerator_def, LinearMap.sum_apply, LinearMap.smul_apply, ← Finset.sum_neg_distrib,
    inner_sum, ← smul_neg, inner_smul_right, Complex.re_sum, Complex.re_ofReal_mul]
  exact Finset.sum_congr rfl fun e _ ↦
    congr_arg (q e * ·) (re_inner_neg_permVertexLap_sym2Swap e f)

theorem re_inner_neg_ipGenerator_eq_sum_sym2 [DecidableEq V] (q : Sym2 V → ℝ)
    (h : EuclideanSpace ℂ (Equiv.Perm V)) :
    (inner ℂ h (-ipGenerator q h)).re =
      ∑ e : Sym2 V, q e * (inner ℂ h (-permLeftRegLap (sym2Swap e) h)).re := by
  simp only [ipGenerator_def, LinearMap.sum_apply, LinearMap.smul_apply, ← Finset.sum_neg_distrib,
    inner_sum, ← smul_neg, inner_smul_right, Complex.re_sum, Complex.re_ofReal_mul]

theorem re_inner_neg_rwGenerator_real_eq (q : Sym2 V → ℝ) (u : V → ℝ) :
    (inner ℂ (realToComplexEuclidean u) (-rwGenerator q (realToComplexEuclidean u))).re =
      (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, q s(x, y) * (u x - u y) ^ 2 := by
  have h1 : (inner ℂ (realToComplexEuclidean u) (-rwGenerator q (realToComplexEuclidean u))).re =
      ∑ x : V, ∑ y : V, q s(x, y) * u x * (u x - u y) := by
    rw [PiLp.inner_apply, Complex.re_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [PiLp.neg_apply, rwGenerator_realToComplexEuclidean_apply, jumpGenerator_apply,
      realToComplexEuclidean_apply, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_neg,
      ← Complex.ofReal_mul, Complex.ofReal_re, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  have h2 : ∑ x : V, ∑ y : V, q s(x, y) * u x * (u x - u y) =
      ∑ x : V, ∑ y : V, q s(x, y) * u y * (u y - u x) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [Sym2.eq_swap]
  have hsum : (∑ x : V, ∑ y : V, q s(x, y) * u x * (u x - u y)) +
      (∑ x : V, ∑ y : V, q s(x, y) * u y * (u y - u x)) =
      ∑ x : V, ∑ y : V, q s(x, y) * (u x - u y) ^ 2 := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- Spectral-gap contraction $\gamma^{\mathrm{IP}}(q) \le \gamma^{\mathrm{RW}}(q)$. -/
theorem ipSpectralGap_le_rwSpectralGap (q : Sym2 V → ℝ) : ipSpectralGap q ≤ rwSpectralGap q := by
  classical
  rw [ipSpectralGap_def, rwSpectralGap_def, ipGenerator_eq_permWeightedLeftRegLap,
    rwGenerator_eq_permWeightedVertexLap]
  exact markovSpectralGap_permWeightedLeftRegLap_le (transpositionRate q)

theorem rwSpectralGap_mono {q₁ q₂ : Sym2 V → ℝ}
    (h : ∀ e : Sym2 V, ¬ e.IsDiag → q₁ e ≤ q₂ e) : rwSpectralGap q₁ ≤ rwSpectralGap q₂ := by
  classical
  refine markovSpectralGap_mono fun f _ ↦ ?_
  rw [re_inner_neg_rwGenerator_eq_sum_sym2, re_inner_neg_rwGenerator_eq_sum_sym2]
  exact Finset.sum_le_sum fun e _ ↦ if hd : e.IsDiag then by simp [sym2DiffNormSq_of_isDiag f hd]
    else mul_le_mul_of_nonneg_right (h e hd) (sym2DiffNormSq_nonneg f e)

theorem ipSpectralGap_mono {q₁ q₂ : Sym2 V → ℝ}
    (h : ∀ e : Sym2 V, ¬ e.IsDiag → q₁ e ≤ q₂ e) : ipSpectralGap q₁ ≤ ipSpectralGap q₂ := by
  classical
  rw [ipSpectralGap_def, ipSpectralGap_def]; refine markovSpectralGap_mono fun f _ ↦ ?_
  rw [re_inner_neg_ipGenerator_eq_sum_sym2, re_inner_neg_ipGenerator_eq_sum_sym2]
  exact Finset.sum_le_sum fun e _ ↦ if hd : e.IsDiag then by simp [sym2Swap_of_isDiag hd]
    else mul_le_mul_of_nonneg_right (h e hd) (re_inner_neg_permLeftRegLap_nonneg _ f)

theorem rwSpectralGap_nonneg {q : Sym2 V → ℝ} (hq : ∀ e : Sym2 V, ¬ e.IsDiag → 0 ≤ q e) :
    0 ≤ rwSpectralGap q :=
  (show rwSpectralGap (0 : Sym2 V → ℝ) = 0 by simp [rwSpectralGap_def, rwGenerator_def]) ▸
    rwSpectralGap_mono hq

theorem ipSpectralGap_nonneg {q : Sym2 V → ℝ} (hq : ∀ e : Sym2 V, ¬ e.IsDiag → 0 ≤ q e) :
    0 ≤ ipSpectralGap q := by
  classical
  exact (show ipSpectralGap (0 : Sym2 V → ℝ) = 0 by simp [ipSpectralGap_def, ipGenerator_def]) ▸
    ipSpectralGap_mono hq

private def sym2MapEquiv {V₁ V₂ : Type*} (e : V₁ ≃ V₂) : Sym2 V₁ ≃ Sym2 V₂ :=
  ⟨Sym2.map e, Sym2.map e.symm, fun _ ↦ by simp [Sym2.map_map], fun _ ↦ by simp [Sym2.map_map]⟩

private lemma permCongr_sym2Swap {V₁ V₂ : Type*} (e : V₁ ≃ V₂) (p : Sym2 V₁) :
    e.permCongr (sym2Swap p) = sym2Swap (p.map e) := by
  classical induction p using Sym2.ind with
  | _ u v =>
    ext y; obtain ⟨x, rfl⟩ := e.surjective y
    simp only [Sym2.map_mk, sym2Swap_mk, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    by_cases h1 : x = u <;> by_cases h2 : x = v <;> simp [h1, h2, Equiv.swap_apply_def]

theorem rwSpectralGap_comap_equiv {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (e : V₁ ≃ V₂) (q : Sym2 V₂ → ℝ) :
    rwSpectralGap (fun p ↦ q (p.map e)) = rwSpectralGap q := by
  apply markovSpectralGap_eq_of_equiv e; intro f
  simp only [rwGenerator_def, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  rw [← Equiv.sum_comp (sym2MapEquiv e)]
  refine Finset.sum_congr rfl fun p _ ↦ congr_arg ((q (p.map e) : ℂ) • ·) (by
    ext y; have h2 : e (sym2Swap p (e.symm y)) = sym2Swap (p.map e) y := by
      rw [← permCongr_sym2Swap e p]; rfl
    change permVertexLap (sym2Swap p) f (e.symm y) =
      permVertexLap (sym2Swap (p.map e)) (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e f) y
    simp only [permVertexLap_apply, sym2Swap_inv, LinearIsometryEquiv.piLpCongrLeft_apply,
      Equiv.piCongrLeft'_apply]; rw [← h2, Equiv.symm_apply_apply])

theorem ipSpectralGap_comap_equiv {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (e : V₁ ≃ V₂) (q : Sym2 V₂ → ℝ) :
    ipSpectralGap (fun p ↦ q (p.map e)) = ipSpectralGap q := by
  classical
  rw [ipSpectralGap_def, ipSpectralGap_def]
  apply markovSpectralGap_eq_of_equiv e.permCongr; intro h
  simp only [ipGenerator_def, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  rw [← Equiv.sum_comp (sym2MapEquiv e)]
  refine Finset.sum_congr rfl fun p _ ↦ congr_arg ((q (p.map e) : ℂ) • ·) (by
    ext τ; have h2 : e.permCongr (sym2Swap p * e.permCongr.symm τ) = sym2Swap (p.map e) * τ := by
      rw [show e.permCongr (sym2Swap p * e.permCongr.symm τ) = e.permCongr (sym2Swap p) *
        e.permCongr (e.permCongr.symm τ) by ext y; simp [Equiv.Perm.mul_apply],
        permCongr_sym2Swap, Equiv.apply_symm_apply]
    change permLeftRegLap (sym2Swap p) h (e.permCongr.symm τ) =
      permLeftRegLap (sym2Swap (p.map e))
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.permCongr h) τ
    simp only [permLeftRegLap_apply, sym2Swap_inv, LinearIsometryEquiv.piLpCongrLeft_apply,
      Equiv.piCongrLeft'_apply]; rw [← h2, Equiv.symm_apply_apply])

/-- Continuity of the random walk spectral gap $\gamma^{\mathrm{RW}}$ in pair rates. -/
theorem continuous_rwSpectralGap : Continuous (rwSpectralGap (V := V)) := by
  let C : Sym2 V → (EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V) :=
    fun e ↦ LinearMap.toContinuousLinearMap (permVertexLap (sym2Swap e))
  refine (LipschitzWith.of_dist_le_mul (K := ∑ e : Sym2 V, ‖C e‖₊) fun q₁ q₂ ↦ ?_).continuous
  rw [Real.dist_eq, rwSpectralGap_def, rwSpectralGap_def]
  have hsub : LinearMap.toContinuousLinearMap (rwGenerator q₁ - rwGenerator q₂) =
      ∑ e : Sym2 V, (q₁ e - q₂ e) • C e := ContinuousLinearMap.ext fun f ↦ by
    change (rwGenerator q₁ - rwGenerator q₂) f = (∑ e : Sym2 V, (q₁ e - q₂ e) • C e) f
    simp [C, rwGenerator_def, sub_smul, Finset.sum_sub_distrib]
  calc |markovSpectralGap (rwGenerator q₁) - markovSpectralGap (rwGenerator q₂)|
      ≤ ‖LinearMap.toContinuousLinearMap (rwGenerator q₁ - rwGenerator q₂)‖ :=
        abs_markovSpectralGap_sub_le _ _
    _ ≤ ∑ e : Sym2 V, ‖(q₁ e - q₂ e) • C e‖ := hsub ▸ norm_sum_le _ _
    _ ≤ ∑ e : Sym2 V, dist q₁ q₂ * ‖C e‖ := Finset.sum_le_sum fun e _ ↦ by
        rw [norm_smul, Real.norm_eq_abs, ← Real.dist_eq]
        exact mul_le_mul_of_nonneg_right (dist_le_pi_dist q₁ q₂ e) (norm_nonneg _)
    _ = ↑(∑ e : Sym2 V, ‖C e‖₊) * dist q₁ q₂ := by rw [← Finset.mul_sum, mul_comm]; simp
end FintypePairRate
end PairRate
end ProbabilityTheory

/-! ### Simple-graph bridges -/

namespace SimpleGraph
section GraphBridge
variable {V : Type*}

/-- Indicator pair-rate function $q_G(e) = \mathbf{1}_{\{e \in E(G)\}}$ of a simple graph $G$. -/
def edgeRate (G : SimpleGraph V) (e : Sym2 V) : ℝ := by
  classical exact if e ∈ G.edgeSet then 1 else 0

@[simp, grind =] theorem edgeRate_of_mem {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeSet) :
    G.edgeRate e = 1 := by classical simp [edgeRate, he]

@[simp, grind =] theorem edgeRate_of_notMem {G : SimpleGraph V} {e : Sym2 V} (he : e ∉ G.edgeSet) :
    G.edgeRate e = 0 := by classical simp [edgeRate, he]

theorem edgeRate_mk (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    G.edgeRate s(u, v) = if G.Adj u v then 1 else 0 := by by_cases h : G.Adj u v <;> simp [h]

theorem edgeRate_nonneg (G : SimpleGraph V) (e : Sym2 V) : 0 ≤ G.edgeRate e := by
  by_cases h : e ∈ G.edgeSet <;> simp [h]

theorem edgeRate_le_one (G : SimpleGraph V) (e : Sym2 V) : G.edgeRate e ≤ 1 := by
  by_cases h : e ∈ G.edgeSet <;> simp [h]

theorem edgeRate_mono {G H : SimpleGraph V} (h : G ≤ H) (e : Sym2 V) :
    G.edgeRate e ≤ H.edgeRate e := by
  by_cases he : e ∈ G.edgeSet
  · rw [G.edgeRate_of_mem he, H.edgeRate_of_mem (SimpleGraph.edgeSet_mono h he)]
  · rw [G.edgeRate_of_notMem he]; exact H.edgeRate_nonneg e

theorem Iso.edgeRate_map {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    («φ» : G₁ ≃g G₂) (e : Sym2 V₁) : G₂.edgeRate (e.map «φ») = G₁.edgeRate e := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [Sym2.map_mk]; by_cases h : G₁.Adj u v
    · rw [edgeRate_of_mem (G := G₁) (by simpa using h),
        edgeRate_of_mem (G := G₂) (by simpa using «φ».map_rel_iff.mpr h)]
    · rw [edgeRate_of_notMem (G := G₁) (by simpa using h),
        edgeRate_of_notMem (G := G₂) (by simpa [«φ».map_rel_iff] using h)]

/-- Unweighted random walk generator $\Delta(G) = \Delta_V(q_G)$ of a finite simple graph $G$. -/
def rwGenerator [Fintype V] (G : SimpleGraph V) : Module.End ℂ (EuclideanSpace ℂ V) :=
  ProbabilityTheory.rwGenerator G.edgeRate

theorem rwGenerator_def [Fintype V] (G : SimpleGraph V) :
    G.rwGenerator = ProbabilityTheory.rwGenerator G.edgeRate := rfl

/-- Unweighted interchange process generator $\widehat{\Delta}(G) = \widehat{\Delta}_V(q_G)$. -/
def ipGenerator [Fintype V] (G : SimpleGraph V) : Module.End ℂ (EuclideanSpace ℂ (Equiv.Perm V)) :=
  ProbabilityTheory.ipGenerator G.edgeRate

theorem ipGenerator_def [Fintype V] (G : SimpleGraph V) :
    G.ipGenerator = ProbabilityTheory.ipGenerator G.edgeRate := rfl

/-- Random walk spectral gap $\gamma^{\mathrm{RW}}(G) = \gamma^{\mathrm{RW}}(q_G)$. -/
def rwSpectralGap [Fintype V] (G : SimpleGraph V) : ℝ := ProbabilityTheory.rwSpectralGap G.edgeRate

theorem rwSpectralGap_def [Fintype V] (G : SimpleGraph V) :
    G.rwSpectralGap = ProbabilityTheory.rwSpectralGap G.edgeRate := rfl

/-- Interchange process spectral gap $\gamma^{\mathrm{IP}}(G) = \gamma^{\mathrm{IP}}(q_G)$. -/
def ipSpectralGap [Fintype V] (G : SimpleGraph V) : ℝ := ProbabilityTheory.ipSpectralGap G.edgeRate

theorem ipSpectralGap_def [Fintype V] (G : SimpleGraph V) :
    G.ipSpectralGap = ProbabilityTheory.ipSpectralGap G.edgeRate := rfl

theorem rwSpectralGap_nonneg [Fintype V] (G : SimpleGraph V) : 0 ≤ G.rwSpectralGap :=
  ProbabilityTheory.rwSpectralGap_nonneg fun e _ ↦ G.edgeRate_nonneg e

theorem ipSpectralGap_nonneg [Fintype V] (G : SimpleGraph V) : 0 ≤ G.ipSpectralGap :=
  ProbabilityTheory.ipSpectralGap_nonneg fun e _ ↦ G.edgeRate_nonneg e

theorem ipSpectralGap_le_rwSpectralGap [Fintype V] (G : SimpleGraph V) :
    G.ipSpectralGap ≤ G.rwSpectralGap :=
  ProbabilityTheory.ipSpectralGap_le_rwSpectralGap G.edgeRate

theorem rwSpectralGap_mono [Fintype V] {G H : SimpleGraph V} (h : G ≤ H) :
    G.rwSpectralGap ≤ H.rwSpectralGap :=
  ProbabilityTheory.rwSpectralGap_mono fun e _ ↦ G.edgeRate_mono h e

theorem ipSpectralGap_mono [Fintype V] {G H : SimpleGraph V} (h : G ≤ H) :
    G.ipSpectralGap ≤ H.ipSpectralGap :=
  ProbabilityTheory.ipSpectralGap_mono fun e _ ↦ G.edgeRate_mono h e

theorem Iso.rwSpectralGap_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} («φ» : G₁ ≃g G₂) :
    G₁.rwSpectralGap = G₂.rwSpectralGap := by
  rw [rwSpectralGap_def, rwSpectralGap_def,
    ← ProbabilityTheory.rwSpectralGap_comap_equiv «φ».toEquiv G₂.edgeRate]
  congr 1; ext e; exact («φ».edgeRate_map e).symm

theorem Iso.ipSpectralGap_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} («φ» : G₁ ≃g G₂) :
    G₁.ipSpectralGap = G₂.ipSpectralGap := by
  rw [ipSpectralGap_def, ipSpectralGap_def,
    ← ProbabilityTheory.ipSpectralGap_comap_equiv «φ».toEquiv G₂.edgeRate]
  congr 1; ext e; exact («φ».edgeRate_map e).symm

/-- Edge-sum Dirichlet form $\mathrm{Re}\,\langle f, -\Delta(G) f \rangle = \sum_{e \in E(G)}
\lvert f(u) - f(v) \rvert^2$ for a finite simple graph $G$. -/
theorem re_inner_neg_rwGenerator_eq_sum_sym2 [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : EuclideanSpace ℂ V) :
    (inner ℂ f (-G.rwGenerator f)).re =
      ∑ e ∈ Finset.univ.filter (fun e : Sym2 V ↦ e ∈ G.edgeSet),
        ProbabilityTheory.sym2DiffNormSq f e := by
  rw [rwGenerator_def, ProbabilityTheory.re_inner_neg_rwGenerator_eq_sum_sym2, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases he : e ∈ G.edgeSet <;> simp [he]

/-- Quadratic-form identification $\langle u, -\Delta(G) u \rangle = u^{\mathsf{T}} L(G) u$. -/
theorem re_inner_neg_rwGenerator_real_eq_lapMatrix [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V → ℝ) :
    (inner ℂ (ProbabilityTheory.realToComplexEuclidean u)
      (-G.rwGenerator (ProbabilityTheory.realToComplexEuclidean u))).re =
      u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) := by
  rw [rwGenerator_def, ProbabilityTheory.re_inner_neg_rwGenerator_real_eq,
    ← Matrix.toLinearMap₂'_apply', G.lapMatrix_toLinearMap₂' ℝ u, one_div, div_eq_inv_mul]
  congr 1; exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
    rw [G.edgeRate_mk]; split_ifs <;> ring

/-- Identification $\gamma^{\mathrm{RW}}(G) = a(G)$ of the unweighted random walk spectral gap
with the combinatorial Laplacian algebraic connectivity of a finite simple graph $G$. -/
theorem rwSpectralGap_eq_algebraicConnectivity [Fintype V] (G : SimpleGraph V) :
    G.rwSpectralGap = G.algebraicConnectivity := by
  classical
  rw [rwSpectralGap_def, ProbabilityTheory.rwSpectralGap_def, ← G.rwGenerator_def,
    ProbabilityTheory.markovSpectralGap_eq_sInf_real fun u x ↦ by
      rw [G.rwGenerator_def, ProbabilityTheory.rwGenerator_realToComplexEuclidean_apply]; simp,
    G.algebraicConnectivity_eq_sInf_lapMatrix]
  congr 1; ext r; constructor
  · rintro ⟨u, ⟨hu1, hu0⟩, rfl⟩
    exact ⟨u, hu1, hu0, G.re_inner_neg_rwGenerator_real_eq_lapMatrix u⟩
  · rintro ⟨u, hu1, hu0, rfl⟩
    exact ⟨u, ⟨hu1, hu0⟩, G.re_inner_neg_rwGenerator_real_eq_lapMatrix u⟩

/-- Fiedler's connectivity criterion for the unweighted random walk spectral gap: on any nontrivial
finite vertex set, $0 < \gamma^{\mathrm{RW}}(G)$ if and only if $G$ is connected. -/
theorem rwSpectralGap_pos_iff_connected [Fintype V] [Nontrivial V] (G : SimpleGraph V) :
    0 < G.rwSpectralGap ↔ G.Connected := by
  rw [G.rwSpectralGap_eq_algebraicConnectivity, G.algebraicConnectivity_pos_iff_connected]

end GraphBridge
end SimpleGraph

end

section

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


/-!
# Aldous's Spectral-Gap Condition and the Handjani–Jungreis Theorem

Aldous's spectral-gap equality $\gamma^{\mathrm{IP}}(q) = \gamma^{\mathrm{RW}}(q)$ for pair-rate
interchange processes and finite simple graphs, exact small-system evaluations, the coset fiber
bijection on symmetric groups, the Handjani–Jungreis inductive criterion, pendant-vertex
monotonicity, Aldous's property for finite trees and path graphs with the $2/n^2$ path-gap lower
bound, and the signed negative-rate counterexample on $\mathrm{Fin}\,3$.

## Main definitions and results

* `ProbabilityTheory.SatisfiesAldousCondition`, `ProbabilityTheory.satisfiesAldousCondition_iff`,
  `ProbabilityTheory.satisfiesAldousCondition_iff_le`,
  `ProbabilityTheory.satisfiesAldousCondition_comap_equiv`.
* `ProbabilityTheory.rwSpectralGap_of_subsingleton`,
  `ProbabilityTheory.ipSpectralGap_of_subsingleton`,
  `ProbabilityTheory.satisfiesAldousCondition_of_subsingleton`,
  `ProbabilityTheory.rwSpectralGap_fin_two`, `ProbabilityTheory.ipSpectralGap_fin_two`,
  `ProbabilityTheory.satisfiesAldousCondition_fin_two`,
  `ProbabilityTheory.rwSpectralGap_of_card_eq_two`,
  `ProbabilityTheory.ipSpectralGap_of_card_eq_two`,
  `ProbabilityTheory.satisfiesAldousCondition_of_card_eq_two`.
* `ProbabilityTheory.extendPermLast`, `ProbabilityTheory.permFiberEquiv`.
* `ProbabilityTheory.satisfiesAldousCondition_of_increasing_step`,
  `ProbabilityTheory.satisfiesAldousCondition_forall_of_increasing_rates`,
  `ProbabilityTheory.satisfiesAldousCondition_of_increasing_rates`.
* `ProbabilityTheory.ipSpectralGap_const_neg_one_fin_three_le`,
  `ProbabilityTheory.rwSpectralGap_const_neg_one_fin_three`,
  `ProbabilityTheory.not_satisfiesAldousCondition_const_neg_one_fin_three`,
  `ProbabilityTheory.exists_not_satisfiesAldousCondition_fin_three`,
  `ProbabilityTheory.exists_pos_satisfiesAldousCondition_fin_two`.
* `SimpleGraph.IsAldousGraph`, `SimpleGraph.isAldousGraph_iff`,
  `SimpleGraph.Iso.isAldousGraph_iff`, `SimpleGraph.isAldousGraph_of_subsingleton`,
  `SimpleGraph.rwSpectralGap_le_comap_castSucc_of_pendant`, `SimpleGraph.isAldousGraph_of_pendant`,
  `SimpleGraph.IsTree.isAldousGraph`, `SimpleGraph.isAldousGraph_pathGraph`,
  `SimpleGraph.two_div_sq_le_rwSpectralGap_pathGraph`.

## References

* S. Handjani and D. Jungreis, *Rate of convergence for shuffling cards by transpositions*,
  J. Theoret. Probab. 9 (1996), 983–993.
-/

section
noncomputable section

namespace ProbabilityTheory

/-! ### Aldous's spectral-gap condition -/

section AldousCondition
variable {V : Type*} [Fintype V]

/-- A pair-rate function $q \colon \mathrm{Sym}^2(V) \to \mathbb{R}$ satisfies Aldous's
spectral-gap condition if $\gamma^{\mathrm{IP}}(q) = \gamma^{\mathrm{RW}}(q)$. -/
@[expose]
def SatisfiesAldousCondition (q : Sym2 V → ℝ) : Prop :=
  ipSpectralGap q = rwSpectralGap q

@[simp, grind =]
theorem satisfiesAldousCondition_iff {q : Sym2 V → ℝ} :
    SatisfiesAldousCondition q ↔ ipSpectralGap q = rwSpectralGap q := Iff.rfl

/-- Equivalent one-sided characterization of Aldous's condition via spectral-gap contraction. -/
theorem satisfiesAldousCondition_iff_le {q : Sym2 V → ℝ} :
    SatisfiesAldousCondition q ↔ rwSpectralGap q ≤ ipSpectralGap q :=
  ⟨fun h ↦ h.ge, fun h ↦ le_antisymm (ipSpectralGap_le_rwSpectralGap q) h⟩

/-- Relabeling invariance of Aldous's condition under vertex bijections. -/
theorem satisfiesAldousCondition_comap_equiv {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (e : V₁ ≃ V₂) (q : Sym2 V₂ → ℝ) :
    SatisfiesAldousCondition (fun p ↦ q (p.map e)) ↔ SatisfiesAldousCondition q := by
  simp [ipSpectralGap_comap_equiv, rwSpectralGap_comap_equiv]

end AldousCondition

/-! ### Small-system evaluations and coset fiber bijection -/

section SmallSystems

/-- On a subsingleton vertex set, the random walk spectral gap vanishes. -/
theorem rwSpectralGap_of_subsingleton {V : Type*} [Fintype V] [Subsingleton V] (q : Sym2 V → ℝ) :
    rwSpectralGap q = 0 := by
  rw [rwSpectralGap_def, markovSpectralGap_of_subsingleton]

/-- On a subsingleton vertex set, the interchange process spectral gap vanishes. -/
theorem ipSpectralGap_of_subsingleton {V : Type*} [Fintype V] [Subsingleton V] (q : Sym2 V → ℝ) :
    ipSpectralGap q = 0 := by
  classical
  rw [ipSpectralGap_def, markovSpectralGap_of_subsingleton]

/-- Every pair-rate function on a subsingleton vertex set satisfies Aldous's condition. -/
theorem satisfiesAldousCondition_of_subsingleton {V : Type*} [Fintype V] [Subsingleton V]
    (q : Sym2 V → ℝ) : SatisfiesAldousCondition q := by
  rw [satisfiesAldousCondition_iff, ipSpectralGap_of_subsingleton, rwSpectralGap_of_subsingleton]

private lemma re_inner_eq_markovSpectralGap_of_eigenvector {Ω : Type*} [Fintype Ω]
    {A : Module.End ℂ (EuclideanSpace ℂ Ω)} {f : EuclideanSpace ℂ Ω}
    (hf : ‖f‖ = 1) (heig : (-A) f = (markovSpectralGap A : ℂ) • f) :
    (inner ℂ f (-A f)).re = markovSpectralGap A := by
  rw [show -A f = (-A) f from rfl, heig, inner_smul_right, inner_self_eq_norm_sq_to_K, hf]
  simp

/-- Exact random walk spectral gap $\gamma^{\mathrm{RW}}(q) = 2 q(\{0, 1\})$ on
$\mathrm{Fin}\,2$. -/
theorem rwSpectralGap_fin_two (q : Sym2 (Fin 2) → ℝ) :
    rwSpectralGap q = 2 * q s(0, 1) := by
  obtain ⟨f, hfn, hfo, hfe⟩ := exists_unit_eigenvector_markovSpectralGap
    (isSymmetric_rwGenerator q) (rwGenerator_constOne q)
  have hsum : f 0 + f 1 = 0 := by
    simpa [inner_constOne_eq_sum, Fin.sum_univ_two] using hfo
  have hf1 : f 1 = -f 0 := eq_neg_of_add_eq_zero_right hsum
  have hnorm : ‖f 0‖ ^ 2 + ‖f 1‖ ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq f
    simpa [hfn, Fin.sum_univ_two] using h.symm
  have hf0_sq : ‖f 0‖ ^ 2 = 1 / 2 := by
    rw [hf1, norm_neg] at hnorm; linarith
  have hray := re_inner_eq_markovSpectralGap_of_eigenvector hfn hfe
  rw [← rwSpectralGap_def] at hray
  rw [← hray, re_inner_neg_rwGenerator_eq_sum_sym2]
  rw [Finset.sum_eq_single s(0, 1) (fun e _ he ↦ by
    have hd : e.IsDiag := by
      induction e using Sym2.ind with
      | _ a b => fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]
    simp [sym2DiffNormSq_of_isDiag f hd]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [sym2DiffNormSq_mk, hf1, sub_neg_eq_add, show f 0 + f 0 = (2 : ℂ) * f 0 by ring,
    norm_mul, Complex.norm_ofNat, mul_pow, hf0_sq]
  ring

/-- Exact interchange spectral gap $\gamma^{\mathrm{IP}}(q) = 2 q(\{0, 1\})$ on
$\mathrm{Fin}\,2$. -/
theorem ipSpectralGap_fin_two (q : Sym2 (Fin 2) → ℝ) :
    ipSpectralGap q = 2 * q s(0, 1) := by
  let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ τ := by decide
  have : Nontrivial (Equiv.Perm (Fin 2)) := ⟨⟨1, τ, hne⟩⟩
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, τ} := by decide
  obtain ⟨h, hhn, hho, hhe⟩ := exists_unit_eigenvector_markovSpectralGap
    (isSymmetric_ipGenerator q) (ipGenerator_constOne q)
  have hsum : h 1 + h τ = 0 := by
    simpa [inner_constOne_eq_sum, huniv, hne] using hho
  have hhτ : h τ = -h 1 := eq_neg_of_add_eq_zero_right hsum
  have hnorm : ‖h 1‖ ^ 2 + ‖h τ‖ ^ 2 = 1 := by
    have h1 := EuclideanSpace.norm_sq_eq h
    simpa [hhn, huniv, hne] using h1.symm
  have hh1_sq : ‖h 1‖ ^ 2 = 1 / 2 := by
    rw [hhτ, norm_neg] at hnorm; linarith
  have hray := re_inner_eq_markovSpectralGap_of_eigenvector hhn hhe
  rw [← ipSpectralGap_def] at hray
  rw [← hray, re_inner_neg_ipGenerator_eq_sum_sym2]
  rw [Finset.sum_eq_single s(0, 1) (fun e _ he ↦ by
    have hd : e.IsDiag := by
      induction e using Sym2.ind with
      | _ a b => fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]
    simp [sym2Swap_of_isDiag hd]) (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
  rw [sym2Swap_mk, re_inner_neg_permLeftRegLap_eq_half_sum, huniv, Finset.sum_pair hne]
  have hinv1 : τ⁻¹ * 1 = τ := by decide
  have hinvτ : τ⁻¹ * τ = 1 := inv_mul_cancel τ
  change q s(0, 1) * ((1 / 2 : ℝ) * (‖h 1 - h (τ⁻¹ * 1)‖ ^ 2 + ‖h τ - h (τ⁻¹ * τ)‖ ^ 2)) = _
  rw [hinv1, hinvτ, hhτ, sub_neg_eq_add,
    show h 1 + h 1 = (2 : ℂ) * h 1 by ring,
    show -h 1 - h 1 = -(2 : ℂ) * h 1 by ring,
    norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, mul_pow, hh1_sq]
  ring

/-- Every pair-rate function on $\mathrm{Fin}\,2$ satisfies Aldous's condition. -/
theorem satisfiesAldousCondition_fin_two (q : Sym2 (Fin 2) → ℝ) :
    SatisfiesAldousCondition q := by
  rw [satisfiesAldousCondition_iff, ipSpectralGap_fin_two, rwSpectralGap_fin_two]

private def equivFinTwoOfCardEqTwo {V : Type*} [Fintype V] (hcard : Fintype.card V = 2)
    {u v : V} (huv : u ≠ v) : Fin 2 ≃ V :=
  Equiv.ofBijective (fun i : Fin 2 ↦ if i = 0 then u else v) <|
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [huv.symm],
        by simpa using hcard.symm⟩

/-- Exact random walk spectral gap on any two-element finite vertex set. -/
theorem rwSpectralGap_of_card_eq_two {V : Type*} [Fintype V] (hcard : Fintype.card V = 2)
    {u v : V} (huv : u ≠ v) (q : Sym2 V → ℝ) :
    rwSpectralGap q = 2 * q s(u, v) := by
  let e := equivFinTwoOfCardEqTwo hcard huv
  rw [← rwSpectralGap_comap_equiv e q, rwSpectralGap_fin_two]
  simp [e, equivFinTwoOfCardEqTwo]

/-- Exact interchange spectral gap on any two-element finite vertex set. -/
theorem ipSpectralGap_of_card_eq_two {V : Type*} [Fintype V] (hcard : Fintype.card V = 2)
    {u v : V} (huv : u ≠ v) (q : Sym2 V → ℝ) :
    ipSpectralGap q = 2 * q s(u, v) := by
  let e := equivFinTwoOfCardEqTwo hcard huv
  rw [← ipSpectralGap_comap_equiv e q, ipSpectralGap_fin_two]
  simp [e, equivFinTwoOfCardEqTwo]

/-- Every pair-rate function on a two-element finite vertex set satisfies Aldous's condition. -/
theorem satisfiesAldousCondition_of_card_eq_two {V : Type*} [Fintype V]
    (hcard : Fintype.card V = 2) (q : Sym2 V → ℝ) :
    SatisfiesAldousCondition q := by
  let e : Fin 2 ≃ V := (Fintype.equivFinOfCardEq hcard).symm
  exact (satisfiesAldousCondition_comap_equiv e q).mp (satisfiesAldousCondition_fin_two _)

/-- Extension of a permutation $\tau \in \mathfrak{S}_{\mathrm{Fin}\,m}$ to
$\mathfrak{S}_{\mathrm{Fin}\,(m + 1)}$ fixing `Fin.last m`. -/
@[expose]
def extendPermLast {m : ℕ} (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.lastCases (Fin.last m) (fun x ↦ (τ x).castSucc)
  invFun := Fin.lastCases (Fin.last m) (fun x ↦ (τ.symm x).castSucc)
  left_inv x := by refine Fin.lastCases ?_ (fun y ↦ ?_) x <;> simp
  right_inv x := by refine Fin.lastCases ?_ (fun y ↦ ?_) x <;> simp

@[simp, grind =]
theorem extendPermLast_last {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    extendPermLast τ (Fin.last m) = Fin.last m := by
  simp [extendPermLast]

@[simp, grind =]
theorem extendPermLast_castSucc {m : ℕ} (τ : Equiv.Perm (Fin m)) (x : Fin m) :
    extendPermLast τ x.castSucc = (τ x).castSucc := by
  simp [extendPermLast]

@[simp]
theorem extendPermLast_one {m : ℕ} :
    extendPermLast (1 : Equiv.Perm (Fin m)) = 1 := by
  ext x; refine Fin.lastCases ?_ (fun y ↦ ?_) x <;> simp

/-- `extendPermLast` preserves permutation multiplication. -/
theorem extendPermLast_mul {m : ℕ} (τ₁ τ₂ : Equiv.Perm (Fin m)) :
    extendPermLast (τ₁ * τ₂) = extendPermLast τ₁ * extendPermLast τ₂ := by
  ext x; refine Fin.lastCases ?_ (fun y ↦ ?_) x <;> simp [Equiv.Perm.mul_apply]

@[simp]
theorem extendPermLast_inv {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    extendPermLast τ⁻¹ = (extendPermLast τ)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← extendPermLast_mul, inv_mul_cancel, extendPermLast_one]

/-- `extendPermLast` sends a swap on `Fin m` to the embedded swap on `Fin (m + 1)`. -/
theorem extendPermLast_swap {m : ℕ} (u v : Fin m) :
    extendPermLast (Equiv.swap u v) = Equiv.swap u.castSucc v.castSucc := by
  ext x
  refine Fin.lastCases ?_ (fun y ↦ ?_) x
  · simp [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last u).symm (Fin.castSucc_ne_last v).symm]
  · simp only [extendPermLast_castSucc, Equiv.swap_apply_def]
    split_ifs <;> simp_all

/-- `extendPermLast` intertwines `sym2Swap` with `Sym2.map Fin.castSucc`. -/
theorem extendPermLast_sym2Swap {m : ℕ} (e : Sym2 (Fin m)) :
    extendPermLast (sym2Swap e) = sym2Swap (e.map Fin.castSucc) := by
  induction e using Sym2.ind with
  | _ u v => rw [Sym2.map_mk, sym2Swap_mk, sym2Swap_mk, extendPermLast_swap]

/-- Coset fiber bijection $\Phi_m \colon \mathrm{Fin}\,(m + 1) \times \mathfrak{S}_{\mathrm{Fin}\,m}
\xrightarrow{\sim} \mathfrak{S}_{\mathrm{Fin}\,(m + 1)}$ sending $(k, \tau)$ to
$\widetilde{\tau} \circ (k\ m)$. -/
@[expose]
def permFiberEquiv (m : ℕ) :
    Fin (m + 1) × Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin (m + 1)) where
  toFun p := extendPermLast p.2 * Equiv.swap p.1 (Fin.last m)
  invFun σ :=
    let k := σ⁻¹ (Fin.last m)
    let ρ := σ * Equiv.swap k (Fin.last m)
    have hfix : ρ (Fin.last m) = Fin.last m := by
      simp [ρ, k, Equiv.Perm.mul_apply]
    have hfix_inv : ρ.symm (Fin.last m) = Fin.last m :=
      (Equiv.symm_apply_eq ρ).mpr hfix.symm
    (k, {
      toFun := fun x ↦ ⟨(ρ x.castSucc).val,
        Fin.val_lt_last fun h ↦ Fin.castSucc_ne_last x (ρ.injective (h.trans hfix.symm))⟩
      invFun := fun x ↦ ⟨(ρ.symm x.castSucc).val,
        Fin.val_lt_last fun h ↦ Fin.castSucc_ne_last x (ρ.symm.injective (h.trans hfix_inv.symm))⟩
      left_inv := fun x ↦ Fin.ext <| by
        have hcast : (⟨(ρ x.castSucc).val,
            Fin.val_lt_last fun h ↦ Fin.castSucc_ne_last x (ρ.injective (h.trans hfix.symm))⟩ :
            Fin m).castSucc = ρ x.castSucc := Fin.ext rfl
        change (ρ.symm _).val = x.val
        rw [hcast, Equiv.symm_apply_apply]; rfl
      right_inv := fun x ↦ Fin.ext <| by
        have hcast : (⟨(ρ.symm x.castSucc).val,
            Fin.val_lt_last fun h ↦ Fin.castSucc_ne_last x
              (ρ.symm.injective (h.trans hfix_inv.symm))⟩ :
            Fin m).castSucc = ρ.symm x.castSucc := Fin.ext rfl
        change (ρ _).val = x.val
        rw [hcast, Equiv.apply_symm_apply]; rfl
    })
  left_inv p := by
    rcases p with ⟨k, τ⟩
    have hk : (extendPermLast τ * Equiv.swap k (Fin.last m))⁻¹ (Fin.last m) = k := by
      rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
      simp [Equiv.Perm.mul_apply]
    apply Prod.ext
    · exact hk
    · ext x
      change ((extendPermLast τ * Equiv.swap k (Fin.last m) *
        Equiv.swap ((extendPermLast τ * Equiv.swap k (Fin.last m))⁻¹ (Fin.last m)) (Fin.last m))
        x.castSucc).val = (τ x).val
      rw [hk, mul_assoc, Equiv.swap_mul_self, mul_one, extendPermLast_castSucc, Fin.val_castSucc]
  right_inv σ := by
    dsimp only
    suffices h : extendPermLast _ = σ * Equiv.swap (σ⁻¹ (Fin.last m)) (Fin.last m) by
      rw [h, mul_assoc, Equiv.swap_mul_self, mul_one]
    ext z
    refine Fin.lastCases ?_ (fun y ↦ ?_) z
    · rw [extendPermLast_last]; simp [Equiv.Perm.mul_apply]
    · rw [extendPermLast_castSucc]; rfl

@[simp, grind =]
theorem permFiberEquiv_apply (m : ℕ) (p : Fin (m + 1) × Equiv.Perm (Fin m)) :
    permFiberEquiv m p = extendPermLast p.2 * Equiv.swap p.1 (Fin.last m) := rfl

@[simp, grind =]
theorem permFiberEquiv_symm_apply_fst (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) :
    ((permFiberEquiv m).symm σ).1 = σ⁻¹ (Fin.last m) := rfl

@[simp, grind =]
theorem permFiberEquiv_symm_apply_snd_castSucc (m : ℕ) (σ : Equiv.Perm (Fin (m + 1)))
    (x : Fin m) :
    (((permFiberEquiv m).symm σ).2 x).castSucc =
      (σ * Equiv.swap (σ⁻¹ (Fin.last m)) (Fin.last m)) x.castSucc :=
  Fin.ext rfl

/-- Characterization of the second component of `(permFiberEquiv m).symm σ` via `extendPermLast`. -/
theorem extendPermLast_permFiberEquiv_symm_snd (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) :
    extendPermLast ((permFiberEquiv m).symm σ).2 =
      σ * Equiv.swap (σ⁻¹ (Fin.last m)) (Fin.last m) := by
  ext z
  refine Fin.lastCases ?_ (fun y ↦ ?_) z
  · rw [extendPermLast_last]; simp [Equiv.Perm.mul_apply]
  · rw [extendPermLast_castSucc, permFiberEquiv_symm_apply_snd_castSucc]

end SmallSystems

/-! ### Handjani–Jungreis inductive theorem -/

section HandjaniJungreis

/-- Single-step Handjani–Jungreis theorem: if $m \ge 2$, $q_m$ satisfies Aldous's condition,
$q_{m + 1} \ge 0$ on off-diagonal pairs, $q_m \le q_{m + 1} \circ \iota_{m, *}$ on off-diagonal
pairs, and $\gamma^{\mathrm{RW}}(q_{m + 1}) \le \gamma^{\mathrm{RW}}(q_m)$, then $q_{m + 1}$
satisfies Aldous's condition. -/
theorem satisfiesAldousCondition_of_increasing_step {m : ℕ} (hm : 2 ≤ m)
    {q_m : Sym2 (Fin m) → ℝ} {q_succ : Sym2 (Fin (m + 1)) → ℝ}
    (hAld : SatisfiesAldousCondition q_m)
    (h_nonneg : ∀ e : Sym2 (Fin (m + 1)), ¬ e.IsDiag → 0 ≤ q_succ e)
    (h_inc : ∀ e : Sym2 (Fin m), ¬ e.IsDiag → q_m e ≤ q_succ (e.map Fin.castSucc))
    (h_gap : rwSpectralGap q_succ ≤ rwSpectralGap q_m) :
    SatisfiesAldousCondition q_succ := by
  rw [satisfiesAldousCondition_iff_le]
  have hnt_perm : Nontrivial (Equiv.Perm (Fin (m + 1))) :=
    ⟨⟨1, Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩, fun h ↦ by
      have h0 := Equiv.congr_fun h ⟨0, by omega⟩
      simp [Fin.ext_iff] at h0⟩⟩
  obtain ⟨f, hf_norm, hf_orth, hf_eig⟩ := exists_unit_eigenvector_markovSpectralGap
    (isSymmetric_ipGenerator q_succ) (ipGenerator_constOne q_succ)
  rw [← ipSpectralGap_def] at hf_eig
  by_cases hproj : ∃ k : Fin (m + 1), LinearMap.adjoint (permEvalLift k) f ≠ 0
  · obtain ⟨k, hk⟩ := hproj
    let g := LinearMap.adjoint (permEvalLift k) f
    have hg_orth : inner ℂ (constOne (Fin (m + 1))) g = 0 := by
      rw [LinearMap.adjoint_inner_right, permEvalLift_constOne, hf_orth]
    have hg_eig : (-rwGenerator q_succ) g = (ipSpectralGap q_succ : ℂ) • g := by
      change -(rwGenerator q_succ (LinearMap.adjoint (permEvalLift k) f)) = _
      rw [← LinearMap.comp_apply, rwGenerator_comp_adjoint_permEvalLift, LinearMap.comp_apply,
        ← map_neg, show -ipGenerator q_succ f = (-ipGenerator q_succ) f from rfl, hf_eig, map_smul]
    have hle := markovSpectralGap_mul_norm_sq_le (rwGenerator q_succ) hg_orth
    rw [← rwSpectralGap_def, show -rwGenerator q_succ g = (-rwGenerator q_succ) g from rfl,
      hg_eig, inner_smul_right, inner_self_eq_norm_sq_to_K] at hle
    simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re] at hle
    exact le_of_mul_le_mul_right hle (sq_pos_of_pos (norm_pos_iff.mpr hk))
  · push Not at hproj
    let slice : Fin (m + 1) → EuclideanSpace ℂ (Equiv.Perm (Fin m)) :=
      fun k ↦ WithLp.toLp 2 (fun τ ↦ f (permFiberEquiv m (k, τ)))
    have hslice_orth : ∀ k : Fin (m + 1),
        inner ℂ (constOne (Equiv.Perm (Fin m))) (slice k) = 0 := fun k ↦ by
      rw [inner_constOne_eq_sum]
      have h0 : (LinearMap.adjoint (permEvalLift k) f) (Fin.last m) = 0 := by
        rw [hproj k]; rfl
      rw [adjoint_permEvalLift_apply] at h0
      rw [← h0]
      refine Finset.sum_bij (fun τ _ ↦ permFiberEquiv m (k, τ))
        (fun τ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp [Equiv.Perm.mul_apply]⟩)
        (fun τ₁ _ τ₂ _ heq ↦ congr_arg Prod.snd ((permFiberEquiv m).injective heq))
        (fun σ hσ ↦ ⟨((permFiberEquiv m).symm σ).2, Finset.mem_univ _, ?_⟩)
        (fun _ _ ↦ rfl)
      have hσk : σ⁻¹ (Fin.last m) = k := by
        rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
        exact (Finset.mem_filter.mp hσ).2.symm
      calc permFiberEquiv m (k, ((permFiberEquiv m).symm σ).2)
          = permFiberEquiv m ((permFiberEquiv m).symm σ) := by
            congr 1; exact Prod.ext hσk.symm rfl
        _ = σ := (permFiberEquiv m).apply_symm_apply σ
    have hslice_norm : ∑ k : Fin (m + 1), ‖slice k‖ ^ 2 = 1 := by
      simp_rw [EuclideanSpace.norm_sq_eq]
      change ∑ k : Fin (m + 1), ∑ τ : Equiv.Perm (Fin m), ‖f (permFiberEquiv m (k, τ))‖ ^ 2 = 1
      rw [← Fintype.sum_prod_type', Equiv.sum_comp (permFiberEquiv m) (fun σ ↦ ‖f σ‖ ^ 2),
        ← EuclideanSpace.norm_sq_eq, hf_norm, one_pow]
    have hslice_dir : ∀ e : Sym2 (Fin m),
        (inner ℂ f (-permLeftRegLap (sym2Swap (e.map Fin.castSucc)) f)).re =
          ∑ k : Fin (m + 1), (inner ℂ (slice k) (-permLeftRegLap (sym2Swap e) (slice k))).re := by
      intro e
      simp_rw [re_inner_neg_permLeftRegLap_eq_half_sum, ← Finset.mul_sum]
      congr 1
      rw [← Equiv.sum_comp (permFiberEquiv m), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
      have hmul : (sym2Swap (e.map Fin.castSucc))⁻¹ * permFiberEquiv m (k, τ) =
          permFiberEquiv m (k, (sym2Swap e)⁻¹ * τ) := by
        rw [permFiberEquiv_apply, permFiberEquiv_apply, ← extendPermLast_sym2Swap,
          ← extendPermLast_inv, ← mul_assoc, ← extendPermLast_mul]
      rw [hmul]
    have hray : (inner ℂ f (-ipGenerator q_succ f)).re = ipSpectralGap q_succ := by
      rw [ipSpectralGap_def]
      exact re_inner_eq_markovSpectralGap_of_eigenvector hf_norm (by rwa [← ipSpectralGap_def])
    let emb : Sym2 (Fin m) ↪ Sym2 (Fin (m + 1)) :=
      ⟨Sym2.map Fin.castSucc, Sym2.map.injective (Fin.castSucc_injective m)⟩
    have hstep1 :
        ∑ e : Sym2 (Fin m), q_succ (e.map Fin.castSucc) *
            (inner ℂ f (-permLeftRegLap (sym2Swap (e.map Fin.castSucc)) f)).re ≤
          ipSpectralGap q_succ := by
      rw [← hray, re_inner_neg_ipGenerator_eq_sum_sym2]
      calc ∑ e : Sym2 (Fin m), q_succ (e.map Fin.castSucc) *
              (inner ℂ f (-permLeftRegLap (sym2Swap (e.map Fin.castSucc)) f)).re
          = ∑ e' ∈ Finset.univ.map emb,
              q_succ e' * (inner ℂ f (-permLeftRegLap (sym2Swap e') f)).re := by
            rw [Finset.sum_map]; rfl
        _ ≤ ∑ e' : Sym2 (Fin (m + 1)),
              q_succ e' * (inner ℂ f (-permLeftRegLap (sym2Swap e') f)).re := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e' _ _ ↦ ?_
            by_cases hd : e'.IsDiag
            · simp [sym2Swap_of_isDiag hd]
            · exact mul_nonneg (h_nonneg e' hd) (re_inner_neg_permLeftRegLap_nonneg _ f)
    have hstep2 :
        ∑ e : Sym2 (Fin m), q_m e *
            (inner ℂ f (-permLeftRegLap (sym2Swap (e.map Fin.castSucc)) f)).re ≤
          ∑ e : Sym2 (Fin m), q_succ (e.map Fin.castSucc) *
            (inner ℂ f (-permLeftRegLap (sym2Swap (e.map Fin.castSucc)) f)).re := by
      refine Finset.sum_le_sum fun e _ ↦ ?_
      by_cases hd : e.IsDiag
      · have hd' : (e.map Fin.castSucc).IsDiag := by
          induction e using Sym2.ind with
          | _ u v => simp_all
        simp [sym2Swap_of_isDiag hd']
      · exact mul_le_mul_of_nonneg_right (h_inc e hd) (re_inner_neg_permLeftRegLap_nonneg _ f)
    have hstep3 :
        ∑ k : Fin (m + 1), (inner ℂ (slice k) (-ipGenerator q_m (slice k))).re =
          ∑ e : Sym2 (Fin m), q_m e *
            (inner ℂ f (-permLeftRegLap (sym2Swap (e.map Fin.castSucc)) f)).re := by
      simp_rw [re_inner_neg_ipGenerator_eq_sum_sym2, hslice_dir, Finset.mul_sum]
      exact Finset.sum_comm
    have hstep4 :
        ipSpectralGap q_m ≤
          ∑ k : Fin (m + 1), (inner ℂ (slice k) (-ipGenerator q_m (slice k))).re := by
      calc ipSpectralGap q_m
          = ipSpectralGap q_m * ∑ k : Fin (m + 1), ‖slice k‖ ^ 2 := by rw [hslice_norm, mul_one]
        _ = ∑ k : Fin (m + 1), ipSpectralGap q_m * ‖slice k‖ ^ 2 := Finset.mul_sum _ _ _
        _ ≤ ∑ k : Fin (m + 1), (inner ℂ (slice k) (-ipGenerator q_m (slice k))).re := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [ipSpectralGap_def]
            exact markovSpectralGap_mul_norm_sq_le (ipGenerator q_m) (hslice_orth k)
    linarith [hAld.symm, h_gap]

/-- Handjani–Jungreis increasing-sequence theorem: if pair rates $(q_k)_{2 \le k \le N}$ are
nonnegative, edgewise nondecreasing under `Fin.castSucc`, and have nonincreasing random walk
spectral gaps, then every $q_k$ for $2 \le k \le N$ satisfies Aldous's condition. -/
theorem satisfiesAldousCondition_forall_of_increasing_rates {N : ℕ}
    (q : ∀ k : ℕ, Sym2 (Fin k) → ℝ)
    (h_nonneg : ∀ k, 2 ≤ k → k ≤ N → ∀ e : Sym2 (Fin k), ¬ e.IsDiag → 0 ≤ q k e)
    (h_inc : ∀ k, 2 ≤ k → k < N → ∀ e : Sym2 (Fin k), ¬ e.IsDiag →
      q k e ≤ q (k + 1) (e.map Fin.castSucc))
    (h_gap : ∀ k, 2 ≤ k → k < N → rwSpectralGap (q (k + 1)) ≤ rwSpectralGap (q k)) :
    ∀ k, 2 ≤ k → k ≤ N → SatisfiesAldousCondition (q k) := by
  intro k hk2 hkN
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hk2 with h2 | hlt
    · have hk1 : k = 1 := by omega
      subst hk1
      exact satisfiesAldousCondition_fin_two (q 2)
    · have hk2' : 2 ≤ k := by omega
      exact satisfiesAldousCondition_of_increasing_step hk2'
        (ih hk2' (by omega))
        (h_nonneg (k + 1) hk2 hkN)
        (h_inc k hk2' (by omega))
        (h_gap k hk2' (by omega))

/-- Final-index corollary of the Handjani–Jungreis increasing-sequence theorem. -/
theorem satisfiesAldousCondition_of_increasing_rates {N : ℕ} (hN : 2 ≤ N)
    (q : ∀ k : ℕ, Sym2 (Fin k) → ℝ)
    (h_nonneg : ∀ k, 2 ≤ k → k ≤ N → ∀ e : Sym2 (Fin k), ¬ e.IsDiag → 0 ≤ q k e)
    (h_inc : ∀ k, 2 ≤ k → k < N → ∀ e : Sym2 (Fin k), ¬ e.IsDiag →
      q k e ≤ q (k + 1) (e.map Fin.castSucc))
    (h_gap : ∀ k, 2 ≤ k → k < N → rwSpectralGap (q (k + 1)) ≤ rwSpectralGap (q k)) :
    SatisfiesAldousCondition (q N) :=
  satisfiesAldousCondition_forall_of_increasing_rates q h_nonneg h_inc h_gap N hN le_rfl

end HandjaniJungreis

/-! ### Signed negative-rate counterexample and non-vacuity -/

section Counterexample

/-- On $\mathrm{Fin}\,3$ with constant negative rate $q \equiv -1$, the alternating sign character
witnesses $\gamma^{\mathrm{IP}}(q) \le -6$. -/
theorem ipSpectralGap_const_neg_one_fin_three_le :
    ipSpectralGap (fun _ : Sym2 (Fin 3) ↦ (-1 : ℝ)) ≤ -6 := by
  let sgn : EuclideanSpace ℂ (Equiv.Perm (Fin 3)) :=
    WithLp.toLp 2 (fun σ ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ))
  have hsgn_norm_apply : ∀ σ : Equiv.Perm (Fin 3), ‖sgn σ‖ = 1 := fun σ ↦ by
    change ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hsgn_orth : inner ℂ (constOne (Equiv.Perm (Fin 3))) sgn = 0 := by
    rw [inner_constOne_eq_sum]
    let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    have hτ : (Equiv.Perm.sign τ : ℤ) = -1 := by
      simp [τ, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]
    have hneg : ∑ σ : Equiv.Perm (Fin 3), sgn σ = -(∑ σ : Equiv.Perm (Fin 3), sgn σ) := by
      conv_lhs => rw [← Equiv.sum_comp (Equiv.mulLeft τ)]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      change ((Equiv.Perm.sign (τ * σ) : ℤ) : ℂ) = -((Equiv.Perm.sign σ : ℤ) : ℂ)
      rw [map_mul, Units.val_mul, hτ, neg_one_mul, Int.cast_neg]
    have h2 : (2 : ℂ) * ∑ σ : Equiv.Perm (Fin 3), sgn σ = 0 := by
      linear_combination hneg
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hsgn_norm_sq : ‖sgn‖ ^ 2 = 6 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [hsgn_norm_apply, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hcard : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
      rw [Fintype.card_perm, Fintype.card_fin]; decide
    exact_mod_cast hcard
  have hterm : ∀ e : Sym2 (Fin 3), ¬ e.IsDiag →
      (inner ℂ sgn (-permLeftRegLap (sym2Swap e) sgn)).re = 12 := fun e he ↦ by
    rw [re_inner_neg_permLeftRegLap_eq_half_sum]
    have hsign : (Equiv.Perm.sign (sym2Swap e)⁻¹ : ℤ) = -1 := by
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := by simpa using he
        rw [sym2Swap_inv, sym2Swap_mk, Equiv.Perm.sign_swap huv]; rfl
    have hdiff : ∀ σ : Equiv.Perm (Fin 3),
        ‖sgn σ - sgn ((sym2Swap e)⁻¹ * σ)‖ ^ 2 = 4 := fun σ ↦ by
      have hmul : sgn ((sym2Swap e)⁻¹ * σ) = -sgn σ := by
        change ((Equiv.Perm.sign ((sym2Swap e)⁻¹ * σ) : ℤ) : ℂ) =
          -((Equiv.Perm.sign σ : ℤ) : ℂ)
        rw [map_mul, Units.val_mul, hsign, neg_one_mul, Int.cast_neg]
      rw [hmul, sub_neg_eq_add, show sgn σ + sgn σ = (2 : ℂ) * sgn σ by ring,
        norm_mul, Complex.norm_ofNat, hsgn_norm_apply]
      norm_num
    simp_rw [hdiff, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card (Equiv.Perm (Fin 3)) : ℝ) = 6 := by
      rw [Fintype.card_perm, Fintype.card_fin]; norm_num
    rw [hcard]; norm_num
  have hdir : (inner ℂ sgn (-ipGenerator (fun _ : Sym2 (Fin 3) ↦ (-1 : ℝ)) sgn)).re = -36 := by
    rw [re_inner_neg_ipGenerator_eq_sum_sym2]
    rw [show ∑ e : Sym2 (Fin 3), (-1 : ℝ) * (inner ℂ sgn (-permLeftRegLap (sym2Swap e) sgn)).re =
        ∑ e ∈ Finset.univ.filter (fun e : Sym2 (Fin 3) ↦ ¬ e.IsDiag),
          (-1 : ℝ) * (inner ℂ sgn (-permLeftRegLap (sym2Swap e) sgn)).re by
      symm
      exact Finset.sum_subset (Finset.filter_subset _ _) fun e _ he ↦ by
        simp [sym2Swap_of_isDiag (by simpa using he : e.IsDiag)]]
    rw [Finset.sum_congr rfl fun e he ↦ by rw [hterm e (Finset.mem_filter.mp he).2]]
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard3 : (Finset.univ.filter (fun e : Sym2 (Fin 3) ↦ ¬ e.IsDiag)).card = 3 := by decide
    rw [hcard3]; norm_num
  have hle := markovSpectralGap_mul_norm_sq_le
    (ipGenerator (fun _ : Sym2 (Fin 3) ↦ (-1 : ℝ))) hsgn_orth
  rw [← ipSpectralGap_def, hsgn_norm_sq, hdir] at hle
  linarith

/-- On $\mathrm{Fin}\,3$ with constant negative rate $q \equiv -1$, the random walk spectral gap
equals $-3$. -/
theorem rwSpectralGap_const_neg_one_fin_three :
    rwSpectralGap (fun _ : Sym2 (Fin 3) ↦ (-1 : ℝ)) = -3 := by
  obtain ⟨f, hfn, hfo, hfe⟩ := exists_unit_eigenvector_markovSpectralGap
    (isSymmetric_rwGenerator (fun _ : Sym2 (Fin 3) ↦ (-1 : ℝ)))
    (rwGenerator_constOne _)
  have hsum : f 0 + f 1 + f 2 = 0 := by
    simpa [inner_constOne_eq_sum, Fin.sum_univ_three, add_assoc] using hfo
  have hnorm : ‖f 0‖ ^ 2 + ‖f 1‖ ^ 2 + ‖f 2‖ ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq f
    simpa [hfn, Fin.sum_univ_three, add_assoc] using h.symm
  have hray := re_inner_eq_markovSpectralGap_of_eigenvector hfn hfe
  rw [← rwSpectralGap_def] at hray
  rw [← hray, re_inner_neg_rwGenerator_eq_sum_sym2]
  have hfilt : (Finset.univ.filter (fun e : Sym2 (Fin 3) ↦ ¬ e.IsDiag)) =
      {s(0, 1), s(0, 2), s(1, 2)} := by decide
  rw [show ∑ e : Sym2 (Fin 3), (-1 : ℝ) * sym2DiffNormSq f e =
      ∑ e ∈ Finset.univ.filter (fun e : Sym2 (Fin 3) ↦ ¬ e.IsDiag),
        (-1 : ℝ) * sym2DiffNormSq f e by
    symm
    exact Finset.sum_subset (Finset.filter_subset _ _) fun e _ he ↦ by
      simp [sym2DiffNormSq_of_isDiag f (by simpa using he : e.IsDiag)]]
  rw [hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [sym2DiffNormSq_mk]
  have hpara : ‖f 0 - f 1‖ ^ 2 + ‖f 0 - f 2‖ ^ 2 + ‖f 1 - f 2‖ ^ 2 +
      ‖f 0 + f 1 + f 2‖ ^ 2 = 3 * (‖f 0‖ ^ 2 + ‖f 1‖ ^ 2 + ‖f 2‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im]
    ring
  rw [hsum, norm_zero, zero_pow two_ne_zero, add_zero, hnorm, mul_one] at hpara
  linarith

/-- Constant negative pair rate $q \equiv -1$ on $\mathrm{Fin}\,3$ violates Aldous's condition. -/
theorem not_satisfiesAldousCondition_const_neg_one_fin_three :
    ¬ SatisfiesAldousCondition (fun _ : Sym2 (Fin 3) ↦ (-1 : ℝ)) := by
  rw [satisfiesAldousCondition_iff]
  linarith [ipSpectralGap_const_neg_one_fin_three_le, rwSpectralGap_const_neg_one_fin_three]

/-- Negative witness for `SatisfiesAldousCondition`: signed pair rates can violate Aldous's
spectral-gap equality. -/
theorem exists_not_satisfiesAldousCondition_fin_three :
    ∃ q : Sym2 (Fin 3) → ℝ, ¬ SatisfiesAldousCondition q :=
  ⟨fun _ ↦ (-1 : ℝ), not_satisfiesAldousCondition_const_neg_one_fin_three⟩

/-- Positive non-vacuity witness for `SatisfiesAldousCondition` with strictly positive rates. -/
theorem exists_pos_satisfiesAldousCondition_fin_two :
    ∃ q : Sym2 (Fin 2) → ℝ,
      (∀ e : Sym2 (Fin 2), ¬ e.IsDiag → 0 < q e) ∧ SatisfiesAldousCondition q :=
  ⟨fun _ ↦ 1, fun _ _ ↦ zero_lt_one, satisfiesAldousCondition_fin_two _⟩

end Counterexample
end ProbabilityTheory

/-! ### Aldous graphs, pendant-vertex monotonicity, trees, and path graphs -/

namespace SimpleGraph
section AldousGraph

/-- A finite simple graph $G$ is an Aldous graph if its unweighted edge rate satisfies Aldous's
spectral-gap condition, i.e., $\gamma^{\mathrm{IP}}(G) = \gamma^{\mathrm{RW}}(G)$. -/
@[expose]
def IsAldousGraph {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ProbabilityTheory.SatisfiesAldousCondition G.edgeRate

@[simp, grind =]
theorem isAldousGraph_iff {V : Type*} [Fintype V] {G : SimpleGraph V} :
    G.IsAldousGraph ↔ G.ipSpectralGap = G.rwSpectralGap := by
  rw [IsAldousGraph, ProbabilityTheory.satisfiesAldousCondition_iff,
    ← G.ipSpectralGap_def, ← G.rwSpectralGap_def]

/-- Graph-isomorphism invariance of the Aldous-graph property. -/
theorem Iso.isAldousGraph_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} («φ» : G₁ ≃g G₂) :
    G₁.IsAldousGraph ↔ G₂.IsAldousGraph := by
  simp [«φ».ipSpectralGap_eq, «φ».rwSpectralGap_eq]

/-- Every simple graph on a subsingleton vertex set is an Aldous graph. -/
theorem isAldousGraph_of_subsingleton {V : Type*} [Fintype V] [Subsingleton V]
    (G : SimpleGraph V) : G.IsAldousGraph := by
  rw [isAldousGraph_iff, G.ipSpectralGap_def, G.rwSpectralGap_def,
    ProbabilityTheory.ipSpectralGap_of_subsingleton,
    ProbabilityTheory.rwSpectralGap_of_subsingleton]

private lemma edgeRate_comap_castSucc {m : ℕ} (G : SimpleGraph (Fin (m + 1))) (e : Sym2 (Fin m)) :
    (G.comap Fin.castSucc).edgeRate e = G.edgeRate (e.map Fin.castSucc) := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [Sym2.map_mk]
    by_cases h : G.Adj u.castSucc v.castSucc
    · rw [edgeRate_of_mem (G := G.comap Fin.castSucc) (by simpa using h),
        edgeRate_of_mem (G := G) (by simpa using h)]
    · rw [edgeRate_of_notMem (G := G.comap Fin.castSucc) (by simpa using h),
        edgeRate_of_notMem (G := G) (by simpa using h)]

/-- Pendant-vertex monotonicity for the unweighted random walk spectral gap: if $m \ge 2$ and
`Fin.last m` has at most one neighbor in `Fin m`, then $\gamma^{\mathrm{RW}}(G) \le
\gamma^{\mathrm{RW}}(G[\mathrm{Fin}\,m])$. -/
theorem rwSpectralGap_le_comap_castSucc_of_pendant {m : ℕ} (hm : 2 ≤ m)
    (G : SimpleGraph (Fin (m + 1)))
    (hdeg : ∀ x y : Fin m, G.Adj (Fin.last m) x.castSucc → G.Adj (Fin.last m) y.castSucc → x = y) :
    G.rwSpectralGap ≤ (G.comap Fin.castSucc).rwSpectralGap := by
  classical
  let H := G.comap Fin.castSucc
  have hw_ex : ∃ w : Fin m, ∀ x : Fin m, G.Adj (Fin.last m) x.castSucc → x = w := by
    by_cases h : ∃ x : Fin m, G.Adj (Fin.last m) x.castSucc
    · obtain ⟨w, hw⟩ := h; exact ⟨w, fun x hx ↦ hdeg x w hx hw⟩
    · push Not at h; exact ⟨⟨0, by omega⟩, fun x hx ↦ absurd hx (h x)⟩
  obtain ⟨w, hw⟩ := hw_ex
  have : Nontrivial (Fin m) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  obtain ⟨f, hfn, hfo, hfe⟩ := ProbabilityTheory.exists_unit_eigenvector_markovSpectralGap
    (ProbabilityTheory.isSymmetric_rwGenerator H.edgeRate)
    (ProbabilityTheory.rwGenerator_constOne H.edgeRate)
  have hf_sum : ∑ x : Fin m, f x = 0 := by
    simpa [ProbabilityTheory.inner_constOne_eq_sum] using hfo
  let c : ℂ := f w / ((m + 1 : ℕ) : ℂ)
  let u : EuclideanSpace ℂ (Fin (m + 1)) :=
    WithLp.toLp 2 (Fin.lastCases (f w) (fun x ↦ f x))
  let g : EuclideanSpace ℂ (Fin (m + 1)) :=
    u - c • ProbabilityTheory.constOne (Fin (m + 1))
  have hg_apply_cast : ∀ x : Fin m, g x.castSucc = f x - c := fun x ↦ by
    simp [g, u]
  have hg_apply_last : g (Fin.last m) = f w - c := by
    simp [g, u]
  have hg_orth : inner ℂ (ProbabilityTheory.constOne (Fin (m + 1))) g = 0 := by
    rw [ProbabilityTheory.inner_constOne_eq_sum, Fin.sum_univ_castSucc]
    simp_rw [hg_apply_cast, hg_apply_last]
    rw [Finset.sum_sub_distrib, hf_sum, zero_sub, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    dsimp only [c]
    field_simp [hm1]
    push_cast
    ring
  have hg_norm_sq : 1 ≤ ‖g‖ ^ 2 := by
    have hu_eq : u = g + c • ProbabilityTheory.constOne (Fin (m + 1)) := by
      simp [g]
    have hpyth : ‖u‖ ^ 2 = ‖g‖ ^ 2 + ‖c • ProbabilityTheory.constOne (Fin (m + 1))‖ ^ 2 := by
      rw [hu_eq, norm_add_sq (𝕜 := ℂ), RCLike.re_to_complex, inner_smul_right,
        ← inner_conj_symm, hg_orth, map_zero, mul_zero, Complex.zero_re]
      ring
    have hu_sq : ‖u‖ ^ 2 = 1 + ‖f w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
      have hfsq : ∑ x : Fin m, ‖f x‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, hfn, one_pow]
      rw [← hfsq]
      simp [u]
    have hc_sq : ‖c • ProbabilityTheory.constOne (Fin (m + 1))‖ ^ 2 =
        ‖f w‖ ^ 2 / ((m + 1 : ℕ) : ℝ) := by
      rw [norm_smul, mul_pow, ProbabilityTheory.norm_constOne_sq, Fintype.card_fin]
      dsimp only [c]
      rw [norm_div, Complex.norm_natCast, div_pow]
      have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
      field_simp [hm1.ne']
    have hle_div : ‖f w‖ ^ 2 / ((m + 1 : ℕ) : ℝ) ≤ ‖f w‖ ^ 2 :=
      div_le_self (sq_nonneg _) (by exact_mod_cast (by omega : 1 ≤ m + 1))
    linarith
  have hdir : (inner ℂ g (-G.rwGenerator g)).re = (inner ℂ f (-H.rwGenerator f)).re := by
    rw [G.rwGenerator_def, H.rwGenerator_def,
      ProbabilityTheory.re_inner_neg_rwGenerator_eq_sum_sym2,
      ProbabilityTheory.re_inner_neg_rwGenerator_eq_sum_sym2]
    let emb : Sym2 (Fin m) ↪ Sym2 (Fin (m + 1)) :=
      ⟨Sym2.map Fin.castSucc, Sym2.map.injective (Fin.castSucc_injective m)⟩
    symm
    calc ∑ e : Sym2 (Fin m), H.edgeRate e * ProbabilityTheory.sym2DiffNormSq f e
        = ∑ e : Sym2 (Fin m), G.edgeRate (e.map Fin.castSucc) *
            ProbabilityTheory.sym2DiffNormSq g (e.map Fin.castSucc) := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [edgeRate_comap_castSucc]
          congr 1
          induction e using Sym2.ind with
          | _ x y => simp [hg_apply_cast]
      _ = ∑ e' ∈ Finset.univ.map emb, G.edgeRate e' * ProbabilityTheory.sym2DiffNormSq g e' := by
          rw [Finset.sum_map]; rfl
      _ = ∑ e' : Sym2 (Fin (m + 1)), G.edgeRate e' * ProbabilityTheory.sym2DiffNormSq g e' := by
          refine Finset.sum_subset (Finset.subset_univ _) fun e' _ he' ↦ ?_
          induction e' using Sym2.ind with
          | _ a b =>
            revert he'
            refine Fin.lastCases ?_ (fun x ↦ ?_) a
            · refine Fin.lastCases ?_ (fun y ↦ ?_) b
              · intro _; simp
              · intro _
                by_cases hadj : G.Adj (Fin.last m) y.castSucc
                · have hyw : y = w := hw y hadj
                  subst hyw
                  simp [hg_apply_last, hg_apply_cast]
                · rw [edgeRate_of_notMem (G := G) (by simpa using hadj), zero_mul]
            · refine Fin.lastCases ?_ (fun y ↦ ?_) b
              · intro _
                by_cases hadj : G.Adj (Fin.last m) x.castSucc
                · have hxw : x = w := hw x hadj
                  subst hxw
                  simp [hg_apply_last, hg_apply_cast]
                · rw [edgeRate_of_notMem (G := G) (by simpa [G.adj_comm] using hadj), zero_mul]
              · intro he'
                exfalso
                exact he' (Finset.mem_map.mpr ⟨s(x, y), Finset.mem_univ _, rfl⟩)
  have hf_val : (inner ℂ f (-H.rwGenerator f)).re = H.rwSpectralGap := by
    rw [H.rwGenerator_def, H.rwSpectralGap_def, ProbabilityTheory.rwSpectralGap_def,
      show -ProbabilityTheory.rwGenerator H.edgeRate f =
        (-ProbabilityTheory.rwGenerator H.edgeRate) f from rfl,
      hfe, inner_smul_right, inner_self_eq_norm_sq_to_K, hfn]
    simp
  have hle := ProbabilityTheory.markovSpectralGap_mul_norm_sq_le G.rwGenerator hg_orth
  rw [G.rwGenerator_def, ← ProbabilityTheory.rwSpectralGap_def, ← G.rwSpectralGap_def] at hle
  rw [← G.rwGenerator_def, hdir, hf_val] at hle
  have hnn : 0 ≤ G.rwSpectralGap := G.rwSpectralGap_nonneg
  nlinarith

/-- Aldous-graph inheritance under adding a pendant (degree $\le 1$) vertex. -/
theorem isAldousGraph_of_pendant {m : ℕ} (hm : 2 ≤ m) (G : SimpleGraph (Fin (m + 1)))
    (hdeg : ∀ x y : Fin m, G.Adj (Fin.last m) x.castSucc → G.Adj (Fin.last m) y.castSucc → x = y)
    (hH : (G.comap Fin.castSucc).IsAldousGraph) : G.IsAldousGraph := by
  have hAld : ProbabilityTheory.SatisfiesAldousCondition (G.comap Fin.castSucc).edgeRate := hH
  have hgap := rwSpectralGap_le_comap_castSucc_of_pendant hm G hdeg
  rw [G.rwSpectralGap_def, (G.comap Fin.castSucc).rwSpectralGap_def] at hgap
  exact ProbabilityTheory.satisfiesAldousCondition_of_increasing_step hm hAld
    (fun e _ ↦ G.edgeRate_nonneg e)
    (fun e _ ↦ le_of_eq (edgeRate_comap_castSucc G e))
    hgap

private lemma isAldousGraph_of_isTree_fin :
    ∀ {n : ℕ} (G : SimpleGraph (Fin n)), G.IsTree → G.IsAldousGraph
  | 0, G, _ => G.isAldousGraph_of_subsingleton
  | 1, G, _ => G.isAldousGraph_of_subsingleton
  | 2, G, _ => ProbabilityTheory.satisfiesAldousCondition_fin_two G.edgeRate
  | m + 3, G, hG => by
    classical
    have : Nontrivial (Fin (m + 3)) :=
      ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
    obtain ⟨v, hv⟩ := hG.exists_vert_degree_one_of_nontrivial
    let σ : Equiv.Perm (Fin (m + 3)) := Equiv.swap v (Fin.last (m + 2))
    let G' : SimpleGraph (Fin (m + 3)) := G.comap σ
    let «φ» : G' ≃g G := { toEquiv := σ, map_rel_iff' := Iff.rfl }
    have hG' : G'.IsTree := «φ».isTree_iff.mpr hG
    have hdeg_last : G'.degree (Fin.last (m + 2)) = 1 := by
      rw [degree_eq_one_iff_existsUnique_adj] at hv ⊢
      obtain ⟨u, huv, hu⟩ := hv
      refine ⟨σ⁻¹ u, by simpa [G', σ] using huv, fun y hy ↦ ?_⟩
      have hσy : σ y = u := hu (σ y) (by simpa [G', σ] using hy)
      simpa using congr_arg σ.symm hσy
    have hpend : ∀ x y : Fin (m + 2),
        G'.Adj (Fin.last (m + 2)) x.castSucc →
        G'.Adj (Fin.last (m + 2)) y.castSucc → x = y := fun x y hx hy ↦ by
      obtain ⟨u, _, hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg_last
      exact Fin.castSucc_injective _ ((hu _ hx).trans (hu _ hy).symm)
    let H : SimpleGraph (Fin (m + 2)) := G'.comap Fin.castSucc
    let ψ : H ≃g G'.induce ({Fin.last (m + 2)}ᶜ : Set (Fin (m + 3))) :=
      { toFun := fun x ↦ ⟨x.castSucc, Fin.castSucc_ne_last x⟩
        invFun := fun z ↦ ⟨z.1.val, Fin.val_lt_last z.2⟩
        left_inv := fun x ↦ Fin.ext rfl
        right_inv := fun z ↦ Subtype.ext (Fin.ext rfl)
        map_rel_iff' := Iff.rfl }
    have hH_tree : H.IsTree :=
      ψ.isTree_iff.mpr
        ⟨hG'.connected.induce_compl_singleton_of_degree_eq_one hdeg_last,
          hG'.isAcyclic.induce _⟩
    have hH_ald : H.IsAldousGraph := isAldousGraph_of_isTree_fin H hH_tree
    exact «φ».isAldousGraph_iff.mp (isAldousGraph_of_pendant (by omega) G' hpend hH_ald)

/-- Every finite tree is an Aldous graph. -/
theorem IsTree.isAldousGraph {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree) :
    G.IsAldousGraph := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  let «φ» : G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := by intro a b; simp [G'] }
  exact «φ».isAldousGraph_iff.mpr (isAldousGraph_of_isTree_fin G' («φ».isTree_iff.mp hG))

/-- Every edge of the Hasse graph of a linear order separates its two sides. -/
private theorem linearHasse_acyclic (α : Type*) [LinearOrder α] : (hasse α).IsAcyclic := by
  refine isAcyclic_iff_forall_adj_isBridge.mpr fun u v huv ↦ ?_
  wlog hle : u < v
  · rw [Sym2.eq_swap]
    exact this α v u huv.symm (lt_of_le_of_ne (le_of_not_gt hle) huv.ne.symm)
  refine isBridge_iff.mpr fun ⟨w⟩ ↦ ?_
  have := w.exists_boundary_dart (.Iio v) hle Set.self_notMem_Iio
  grind [Dart.adj, hasse_adj, deleteEdges_adj, CovBy]

/-- Every finite path graph $P_n$ is an Aldous graph. -/
theorem isAldousGraph_pathGraph (n : ℕ) : (SimpleGraph.pathGraph n).IsAldousGraph := by
  rcases n with _ | n
  · exact isAldousGraph_of_subsingleton _
  · exact (show (pathGraph (n+1)).IsTree from
      ⟨pathGraph_connected n, linearHasse_acyclic _⟩).isAldousGraph

private lemma telescope_fin_diff {n : ℕ} (f : EuclideanSpace ℂ (Fin n))
    (a b : ℕ) (hab : a ≤ b) (hb : b < n) :
    f ⟨b, hb⟩ - f ⟨a, by omega⟩ =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) ↦ a ≤ k.1 ∧ k.1 < b),
        (f ⟨k.1 + 1, by omega⟩ - f ⟨k.1, by omega⟩) := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    have hemp : Finset.univ.filter (fun k : Fin (n - 1) ↦ 0 ≤ k.1 ∧ k.1 < 0) = ∅ := by
      ext k; simp
    rw [hemp, Finset.sum_empty, sub_self]
  | succ c ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · have hemp : Finset.univ.filter (fun k : Fin (n - 1) ↦ c + 1 ≤ k.1 ∧ k.1 < c + 1) = ∅ := by
        ext k; simp
      rw [hemp, Finset.sum_empty, sub_self]
    · have hac : a ≤ c := by omega
      let kc : Fin (n - 1) := ⟨c, by omega⟩
      have hfilt : Finset.univ.filter (fun k : Fin (n - 1) ↦ a ≤ k.1 ∧ k.1 < c + 1) =
          insert kc (Finset.univ.filter (fun k : Fin (n - 1) ↦ a ≤ k.1 ∧ k.1 < c)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, kc]
        omega
      have hnotmem : kc ∉ Finset.univ.filter (fun k : Fin (n - 1) ↦ a ≤ k.1 ∧ k.1 < c) := by
        simp [kc]
      rw [hfilt, Finset.sum_insert hnotmem, ← ih hac (by omega)]
      ring

/-- Quadratic lower bound $2 / n^2 \le \gamma^{\mathrm{RW}}(P_n)$ for every path graph on
$n \ge 2$ vertices. -/
theorem two_div_sq_le_rwSpectralGap_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    2 / (n : ℝ) ^ 2 ≤ (SimpleGraph.pathGraph n).rwSpectralGap := by
  classical
  have : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  obtain ⟨f, hfn, hfo, hfe⟩ := ProbabilityTheory.exists_unit_eigenvector_markovSpectralGap
    (ProbabilityTheory.isSymmetric_rwGenerator (pathGraph n).edgeRate)
    (ProbabilityTheory.rwGenerator_constOne (pathGraph n).edgeRate)
  have hf_sum : ∑ x : Fin n, f x = 0 := by
    simpa [ProbabilityTheory.inner_constOne_eq_sum] using hfo
  have hf_norm_sq : ∑ x : Fin n, ‖f x‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hfn, one_pow]
  let d : Fin (n - 1) → ℂ := fun k ↦ f ⟨k.1 + 1, by omega⟩ - f ⟨k.1, by omega⟩
  let E : ℝ := ∑ k : Fin (n - 1), ‖d k‖ ^ 2
  have hE_eq : E = (pathGraph n).rwSpectralGap := by
    have hray : (inner ℂ f (-(pathGraph n).rwGenerator f)).re = (pathGraph n).rwSpectralGap := by
      rw [(pathGraph n).rwGenerator_def, (pathGraph n).rwSpectralGap_def,
        ProbabilityTheory.rwSpectralGap_def,
        show -ProbabilityTheory.rwGenerator (pathGraph n).edgeRate f =
          (-ProbabilityTheory.rwGenerator (pathGraph n).edgeRate) f from rfl,
        hfe, inner_smul_right, inner_self_eq_norm_sq_to_K, hfn]
      simp
    rw [← hray, (pathGraph n).re_inner_neg_rwGenerator_eq_sum_sym2]
    refine Finset.sum_bij (fun k _ ↦ s(⟨k.1, by omega⟩, ⟨k.1 + 1, by omega⟩))
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [mem_edgeSet, pathGraph_adj]; left; rfl⟩)
      (fun k₁ _ k₂ _ heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact Fin.ext (congrArg (Fin.val (n := n)) h1)
        · exfalso
          have h1' : k₁.1 = k₂.1 + 1 := congrArg (Fin.val (n := n)) h1
          have h2' : k₁.1 + 1 = k₂.1 := congrArg (Fin.val (n := n)) h2
          omega)
      (fun e he ↦ by
        have hadj := (Finset.mem_filter.mp he).2
        induction e using Sym2.ind with
        | _ u v =>
          rw [mem_edgeSet, pathGraph_adj] at hadj
          rcases hadj with h | h
          · refine ⟨⟨u.1, by omega⟩, Finset.mem_univ _, ?_⟩
            congr 1; exact Fin.ext h
          · refine ⟨⟨v.1, by omega⟩, Finset.mem_univ _, ?_⟩
            rw [Sym2.eq_swap]; congr 1; exact Fin.ext h)
      (fun k _ ↦ by
        simp [d, norm_sub_rev])
  have hpair_le : ∀ i j : Fin n, ‖f j - f i‖ ^ 2 ≤ (n : ℝ) * E := by
    have hle_ordered : ∀ a b : ℕ, (hab : a ≤ b) → (hb : b < n) →
        ‖f ⟨b, hb⟩ - f ⟨a, by omega⟩‖ ^ 2 ≤ (n : ℝ) * E := fun a b hab hb ↦ by
      let S := Finset.univ.filter (fun k : Fin (n - 1) ↦ a ≤ k.1 ∧ k.1 < b)
      have htel : f ⟨b, hb⟩ - f ⟨a, by omega⟩ = ∑ k ∈ S, d k :=
        telescope_fin_diff f a b hab hb
      have htri : ‖f ⟨b, hb⟩ - f ⟨a, by omega⟩‖ ≤ ∑ k ∈ S, ‖d k‖ := by
        rw [htel]; exact norm_sum_le S d
      have hsq1 : ‖f ⟨b, hb⟩ - f ⟨a, by omega⟩‖ ^ 2 ≤ (∑ k ∈ S, ‖d k‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hcs : (∑ k ∈ S, ‖d k‖) ^ 2 ≤ (S.card : ℝ) * ∑ k ∈ S, ‖d k‖ ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      have hcard_le : (S.card : ℝ) ≤ (n : ℝ) := by
        have h1 : S.card ≤ Fintype.card (Fin (n - 1)) := Finset.card_le_univ S
        rw [Fintype.card_fin] at h1
        exact_mod_cast (by omega : S.card ≤ n)
      have hsum_le : ∑ k ∈ S, ‖d k‖ ^ 2 ≤ E :=
        Finset.sum_le_univ_sum_of_nonneg fun k ↦ sq_nonneg ‖d k‖
      calc ‖f ⟨b, hb⟩ - f ⟨a, by omega⟩‖ ^ 2
          ≤ (S.card : ℝ) * ∑ k ∈ S, ‖d k‖ ^ 2 := hsq1.trans hcs
        _ ≤ (n : ℝ) * E :=
          mul_le_mul hcard_le hsum_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg n)
    intro i j
    rcases le_total i.1 j.1 with h | h
    · exact hle_ordered i.1 j.1 h j.2
    · rw [norm_sub_rev]; exact hle_ordered j.1 i.1 h i.2
  have hdouble_eq : ∑ i : Fin n, ∑ j : Fin n, ‖f j - f i‖ ^ 2 = 2 * (n : ℝ) := by
    have hsplit : ∀ i j : Fin n,
        ‖f j - f i‖ ^ 2 = ‖f j‖ ^ 2 + ‖f i‖ ^ 2 - 2 * (inner ℂ (f j) (f i)).re := fun i j ↦ by
      rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex]; ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ _i : Fin n, ∑ j : Fin n, ‖f j‖ ^ 2 = (n : ℝ) := by
      simp [hf_norm_sq]
    have h2 : ∑ i : Fin n, ∑ _j : Fin n, ‖f i‖ ^ 2 = (n : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hf_norm_sq]
    have h3 : ∑ i : Fin n, ∑ j : Fin n, 2 * (inner ℂ (f j) (f i)).re = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← Finset.mul_sum, ← Complex.re_sum, ← sum_inner, hf_sum, inner_zero_left,
        Complex.zero_re, mul_zero]
    rw [h1, h2, h3]; ring
  have hdouble_le : ∑ i : Fin n, ∑ j : Fin n, ‖f j - f i‖ ^ 2 ≤ (n : ℝ) ^ 3 * E := by
    calc ∑ i : Fin n, ∑ j : Fin n, ‖f j - f i‖ ^ 2
        ≤ ∑ _i : Fin n, ∑ _j : Fin n, (n : ℝ) * E :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpair_le i j
      _ = (n : ℝ) ^ 3 * E := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  rw [hdouble_eq, hE_eq] at hdouble_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_iff₀ (sq_pos_of_pos hn_pos)]
  nlinarith

end AldousGraph
end SimpleGraph

end

section

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


/-!
# Caputo–Liggett–Richthammer Octopus Inequality and Aldous's Spectral-Gap Conjecture

Proof of the Caputo–Liggett–Richthammer (2010) octopus inequality for arbitrary orthogonal and
unitary permutation representations via an inductive sum-of-squares decomposition, the resulting
complete resolution of Aldous's spectral-gap conjecture $\gamma^{\mathrm{IP}}(q) =
\gamma^{\mathrm{RW}}(q)$ for all nonnegative symmetric pair rates and all finite simple graphs,
and the representation-level spectral-gap lower bound.

## Main declarations

* `ProbabilityTheory.octopusInequality_fin`, `ProbabilityTheory.octopusInequality_fin_div`,
  `ProbabilityTheory.octopusInequality_sym2`, `ProbabilityTheory.octopusInequality_sum_erase`,
  `ProbabilityTheory.octopusInequality_complex`,
  `ProbabilityTheory.octopusInequality_fin_three_eq_witness`.
* `ProbabilityTheory.kronReduceRate`, `ProbabilityTheory.rwSpectralGap_le_kronReduceRate`,
  `ProbabilityTheory.satisfiesAldousCondition_of_nonneg`,
  `ProbabilityTheory.ipSpectralGap_eq_rwSpectralGap`,
  `ProbabilityTheory.rwSpectralGap_mul_norm_sq_le_sum_sym2_rep`,
  `SimpleGraph.isAldousGraph_all`, `SimpleGraph.ipSpectralGap_eq_rwSpectralGap`.
-/

-- On the mission pin the endomorphism operations already compute pointwise;
-- the generic function-like instances were added in a later Mathlib revision.
local instance {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] :
    IsMulApplyEqComp (Module.End R M) M := ⟨fun _ _ _ ↦ rfl⟩
local instance {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] :
    IsOneApplyEqSelf (Module.End R M) M := ⟨fun _ ↦ rfl⟩

noncomputable section

open scoped InnerProductSpace

namespace ProbabilityTheory

/-! ### Orthogonal permutation representations and the octopus inequality -/

section OctopusHelpers

private lemma viaEmbeddingHom_swap {α β : Type*} [DecidableEq α] [DecidableEq β]
    (ι : α ↪ β) (u v : α) :
    Equiv.Perm.viaEmbeddingHom ι (Equiv.swap u v) = Equiv.swap (ι u) (ι v) := by
  ext y; rw [Equiv.Perm.viaEmbeddingHom_apply]
  by_cases hy : y ∈ Set.range ι
  · obtain ⟨x, rfl⟩ := hy; rw [Equiv.Perm.viaEmbedding_apply]
    by_cases hxu : x = u
    · subst hxu; simp
    · by_cases hxv : x = v
      · subst hxv; simp
      · rw [Equiv.swap_apply_of_ne_of_ne hxu hxv,
          Equiv.swap_apply_of_ne_of_ne (fun h ↦ hxu (ι.injective h)) (fun h ↦ hxv (ι.injective h))]
  · rw [Equiv.Perm.viaEmbedding_apply_of_notMem (e := Equiv.swap u v) (ι := ι) y hy,
      Equiv.swap_apply_of_ne_of_ne (fun h ↦ hy ⟨u, h.symm⟩) (fun h ↦ hy ⟨v, h.symm⟩)]

private lemma injective_vec4 {α : Type*} {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Function.Injective ![a, b, c, d] := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all

private lemma swap_conj_swap_left {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Equiv.swap a b * Equiv.swap a c * Equiv.swap a b = Equiv.swap c b := by
  ext x; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

private lemma swap_comm_of_disjoint {α : Type*} [DecidableEq α] {a b c d : α}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Equiv.swap a b * Equiv.swap c d = Equiv.swap c d * Equiv.swap a b := by
  ext x; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

private lemma swap_braid {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Equiv.swap a b * Equiv.swap a c * Equiv.swap a b =
      Equiv.swap a c * Equiv.swap a b * Equiv.swap a c := by
  rw [swap_conj_swap_left hab hac hbc, swap_conj_swap_left hac hab hbc.symm, Equiv.swap_comm]

private lemma inner_rep_inv {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : Equiv.Perm V →* (E →ₗ[ℝ] E)) (hρ : ∀ σ x y, ⟪ρ σ x, ρ σ y⟫_ℝ = ⟪x, y⟫_ℝ)
    (σ : Equiv.Perm V) (x y : E) : ⟪ρ σ x, y⟫_ℝ = ⟪x, ρ σ⁻¹ y⟫_ℝ := by
  rw [← hρ σ⁻¹ (ρ σ x) y, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
    one_apply_eq_self]

private lemma inner_rep_swap_symm {V E : Type*} [DecidableEq V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ρ : Equiv.Perm V →* (E →ₗ[ℝ] E))
    (hρ : ∀ σ x y, ⟪ρ σ x, ρ σ y⟫_ℝ = ⟪x, y⟫_ℝ) (u v : V) (x y : E) :
    ⟪ρ (Equiv.swap u v) x, y⟫_ℝ = ⟪x, ρ (Equiv.swap u v) y⟫_ℝ := by
  rw [inner_rep_inv ρ hρ, Equiv.swap_inv]

private lemma inner_one_sub_swap_eq_half_norm_sq {V E : Type*} [DecidableEq V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ρ : Equiv.Perm V →* (E →ₗ[ℝ] E))
    (hρ : ∀ σ x y, ⟪ρ σ x, ρ σ y⟫_ℝ = ⟪x, y⟫_ℝ) (u v : V) (x : E) :
    ⟪x, (1 - ρ (Equiv.swap u v)) x⟫_ℝ = (1 / 2 : ℝ) * ‖x - ρ (Equiv.swap u v) x‖ ^ 2 := by
  have hnorm : ‖ρ (Equiv.swap u v) x‖ = ‖x‖ := by
    have h := hρ (Equiv.swap u v) x x
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg x, norm_nonneg (ρ (Equiv.swap u v) x)]
  rw [norm_sub_sq_real, hnorm, LinearMap.sub_apply, one_apply_eq_self, inner_sub_right,
    real_inner_self_eq_norm_sq]; ring

private lemma inner_one_sub_swap_nonneg {V E : Type*} [DecidableEq V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ρ : Equiv.Perm V →* (E →ₗ[ℝ] E))
    (hρ : ∀ σ x y, ⟪ρ σ x, ρ σ y⟫_ℝ = ⟪x, y⟫_ℝ) (u v : V) (x : E) :
    0 ≤ ⟪x, (1 - ρ (Equiv.swap u v)) x⟫_ℝ := by
  rw [inner_one_sub_swap_eq_half_norm_sq ρ hρ u v x]; positivity

private lemma inner_one_sub_swap_symm {V E : Type*} [DecidableEq V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ρ : Equiv.Perm V →* (E →ₗ[ℝ] E))
    (hρ : ∀ σ x y, ⟪ρ σ x, ρ σ y⟫_ℝ = ⟪x, y⟫_ℝ) (u v : V) (x y : E) :
    ⟪(1 - ρ (Equiv.swap u v)) x, y⟫_ℝ = ⟪x, (1 - ρ (Equiv.swap u v)) y⟫_ℝ := by
  simp only [LinearMap.sub_apply, one_apply_eq_self, inner_sub_left, inner_sub_right,
    inner_rep_swap_symm ρ hρ u v]

private lemma sum_fin_double_split {m : ℕ} {M : Type*} [AddCommMonoid M] (F : Fin m → Fin m → M) :
    ∑ i : Fin m, ∑ j : Fin m, F i j = (∑ i : Fin m, F i i) +
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j), (F i j + F j i) := by
  have hpart : ∀ i : Fin m, ∑ j : Fin m, F i j =
      F i i + (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j), F i j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j < i), F i j) := fun i ↦ by
    have h1 : (Finset.univ : Finset (Fin m)) = insert i
        ((Finset.univ.filter (fun j : Fin m ↦ i < j)) ∪
          (Finset.univ.filter (fun j : Fin m ↦ j < i))) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff]; rcases lt_trichotomy j i with h | rfl | h <;> tauto
    conv_lhs => rw [h1]
    rw [Finset.sum_insert (by simp), Finset.sum_union
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2), ← add_assoc]
  simp_rw [hpart, Finset.sum_add_distrib]
  have hswap : ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j < i), F i j =
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j), F j i := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
  rw [hswap, add_assoc]

private lemma sum_prod_eq_two_mul_sum_sym2 {α : Type*} [Fintype α]
    (s : Finset α) (p : Sym2 α → Prop) [DecidablePred p]
    (hp : ∀ x y, x ≠ y → (p s(x, y) ↔ x ∈ s ∧ y ∈ s))
    (hdiag_p : ∀ x, ¬ p s(x, x)) (F : Sym2 α → ℝ) (hdiag : ∀ x, F s(x, x) = 0) :
    ∑ x ∈ s, ∑ y ∈ s, F s(x, y) = 2 * ∑ e ∈ Finset.univ.filter p, F e := by
  classical
  have h1 : ∑ x ∈ s, ∑ y ∈ s, F s(x, y) =
      ∑ q ∈ (s ×ˢ s).filter (fun q ↦ q.1 ≠ q.2), F s(q.1, q.2) := by
    rw [← Finset.sum_product']; symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnot ↦ ?_
    have heq : q.1 = q.2 := by_contra fun hne ↦ hnot (Finset.mem_filter.mpr ⟨hq, hne⟩)
    rw [heq, hdiag]
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := fun q : α × α ↦ s(q.1, q.2))
    (t := Finset.univ.filter p) (fun q hq ↦ by
      obtain ⟨hmem, hne⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hp q.1 q.2 hne).mpr (Finset.mem_product.mp hmem)⟩),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hpe : p e := (Finset.mem_filter.mp he).2
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := fun h ↦ hdiag_p a (h ▸ hpe)
    obtain ⟨ha, hb⟩ := (hp a b hab).mp hpe
    have hfib : ((s ×ˢ s).filter (fun q ↦ q.1 ≠ q.2)).filter (fun q ↦ s(q.1, q.2) = s(a, b)) =
        {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq, Sym2.eq_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨⟨⟨ha, hb⟩, hab⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨⟨⟨hb, ha⟩, hab.symm⟩, Or.inr ⟨rfl, rfl⟩⟩⟩
    rw [hfib, Finset.sum_pair (fun h ↦ hab (congrArg Prod.fst h))]; simp only [Sym2.eq_swap]; ring

/-! #### The four-point group-algebra positivity lemma in `S_4` -/

private def pairClass4 (x : Fin 4) : Bool := decide (x = 0 ∨ x = 3)

private def isH4 (σ : Equiv.Perm (Fin 4)) : Bool :=
  decide (∃ b : Bool, ∀ x : Fin 4, pairClass4 (σ x) = xor b (pairClass4 x))

private def H4 : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {σ | isH4 σ = true}
  one_mem' := by
    change isH4 1 = true; rw [isH4, decide_eq_true_eq]; exact ⟨false, fun x ↦ by simp⟩
  mul_mem' {σ τ} hσ hτ := by
    change isH4 (σ * τ) = true; change isH4 σ = true at hσ; change isH4 τ = true at hτ
    rw [isH4, decide_eq_true_eq] at hσ hτ ⊢; obtain ⟨b₁, hb₁⟩ := hσ; obtain ⟨b₂, hb₂⟩ := hτ
    exact ⟨xor b₁ b₂, fun x ↦ by rw [Equiv.Perm.mul_apply, hb₁, hb₂, Bool.xor_assoc]⟩
  inv_mem' {σ} hσ := by
    change isH4 σ⁻¹ = true; change isH4 σ = true at hσ; rw [isH4, decide_eq_true_eq] at hσ ⊢
    obtain ⟨b, hb⟩ := hσ; refine ⟨b, fun x ↦ ?_⟩
    have h := hb (σ⁻¹ x); rw [show σ (σ⁻¹ x) = x from Equiv.apply_symm_apply σ x] at h
    rw [h]; cases b <;> cases pairClass4 (σ⁻¹ x) <;> rfl

private lemma card_filter_H4 :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) ↦ isH4 σ = true)).card = 8 := by decide

private lemma card_perm_fin4 : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by
  rw [Fintype.card_perm, Fintype.card_fin]; decide

private def perm4Eq (σ g : Equiv.Perm (Fin 4)) : Bool :=
  (σ 0 == g 0) && (σ 1 == g 1) && (σ 2 == g 2) && (σ 3 == g 3)

private lemma perm4Eq_eq_true_iff (σ g : Equiv.Perm (Fin 4)) : perm4Eq σ g = true ↔ σ = g := by
  constructor
  · intro h; ext x; simp only [perm4Eq, Bool.and_eq_true, beq_iff_eq] at h; fin_cases x <;> tauto
  · rintro rfl; simp [perm4Eq]

private def coeffD4Z (σ : Equiv.Perm (Fin 4)) : ℤ :=
  let t03 : Equiv.Perm (Fin 4) := Equiv.swap 0 3; let t01 : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let t02 : Equiv.Perm (Fin 4) := Equiv.swap 0 2; let t12 : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  let term (g : Equiv.Perm (Fin 4)) : ℤ :=
    (if perm4Eq σ g then 1 else 0) + (if perm4Eq σ (t03 * g) then 1 else 0) +
      (if perm4Eq σ (g * t03) then 1 else 0) + (if perm4Eq σ (t03 * g * t03) then 1 else 0)
  term 1 + term t12 - term t01 - term t02 - term (t01 * t02) - term (t02 * t01) +
    term (t01 * t03 * t02) + term (t02 * t03 * t01)

private lemma coeffD4Z_eq_isH4 :
    ∀ σ : Equiv.Perm (Fin 4), coeffD4Z σ = if isH4 σ then 2 else -1 := by decide

private lemma subgroup_avg_props {V E : Type*} [Fintype V] [DecidableEq V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (τ : Equiv.Perm V →* (E →ₗ[ℝ] E)) (hτ : ∀ σ x y, ⟪τ σ x, τ σ y⟫_ℝ = ⟪x, y⟫_ℝ)
    (p : Equiv.Perm V → Bool) (hinv : ∀ σ, p σ = true → p σ⁻¹ = true)
    (hmul : ∀ σ τ, p σ = true → p τ = true → p (σ * τ) = true) (r : ℝ) :
    let Q : E →ₗ[ℝ] E := r • ∑ σ ∈ Finset.univ.filter (fun σ ↦ p σ = true), τ σ
    (∀ x y : E, ⟪Q x, y⟫_ℝ = ⟪x, Q y⟫_ℝ) ∧ (∀ g, p g = true → τ g * Q = Q) := by
  intro Q; constructor
  · intro x y
    simp only [Q, LinearMap.smul_apply, LinearMap.sum_apply, inner_smul_left, inner_smul_right,
      sum_inner, inner_sum, conj_trivial]
    congr 1; refine Finset.sum_bij (fun σ _ ↦ σ⁻¹)
      (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinv σ (Finset.mem_filter.mp hσ).2⟩)
      (fun _ _ _ _ h ↦ inv_injective h)
      (fun σ hσ ↦ ⟨σ⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hinv σ (Finset.mem_filter.mp hσ).2⟩, inv_inv σ⟩) (fun σ _ ↦ inner_rep_inv τ hτ σ x y)
  · intro g hg
    simp only [Q, Algebra.mul_smul_comm, Finset.mul_sum]; congr 1
    refine Finset.sum_bij (fun σ _ ↦ g * σ)
      (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hmul g σ hg (Finset.mem_filter.mp hσ).2⟩) (fun _ _ _ _ h ↦ mul_left_cancel h)
      (fun σ hσ ↦ ⟨g⁻¹ * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hmul g⁻¹ σ (hinv g hg) (Finset.mem_filter.mp hσ).2⟩, by simp⟩)
      (fun σ _ ↦ (map_mul τ g σ).symm)

private lemma four_point_D_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (τ : Equiv.Perm (Fin 4) →* (E →ₗ[ℝ] E))
    (hτ : ∀ σ x y, ⟪τ σ x, τ σ y⟫_ℝ = ⟪x, y⟫_ℝ) (w : E) :
    let t03 := τ (Equiv.swap 0 3); let t01 := τ (Equiv.swap 0 1)
    let t02 := τ (Equiv.swap 0 2); let t12 := τ (Equiv.swap 1 2)
    let pPos := (1 / 2 : ℝ) • ((1 : E →ₗ[ℝ] E) + t03)
    let pNeg := (1 / 2 : ℝ) • ((1 : E →ₗ[ℝ] E) - t03)
    let D := pPos * ((1 - t01) + (1 - t02) - (1 - t12)) * pPos -
      (2 : ℝ) • (pPos * t01 * pNeg * t02 * pPos + pPos * t02 * pNeg * t01 * pPos)
    0 ≤ ⟪w, D w⟫_ℝ := by
  intro t03 t01 t02 t12 pPos pNeg D
  let s03 : Equiv.Perm (Fin 4) := Equiv.swap 0 3; let s01 : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let s02 : Equiv.Perm (Fin 4) := Equiv.swap 0 2; let s12 : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  have hp_conj : ∀ g : Equiv.Perm (Fin 4), pPos * τ g * pPos =
      ∑ σ : Equiv.Perm (Fin 4), ((1 / 4 : ℝ) * (((if perm4Eq σ g then (1 : ℤ) else 0) +
        (if perm4Eq σ (s03 * g) then 1 else 0) + (if perm4Eq σ (g * s03) then 1 else 0) +
        (if perm4Eq σ (s03 * g * s03) then 1 else 0) : ℤ) : ℝ)) • τ σ := fun g ↦ by
    have hsum : ∀ a : Equiv.Perm (Fin 4),
        ∑ σ : Equiv.Perm (Fin 4), ((1 / 4 : ℝ) * (if σ = a then 1 else 0)) • τ σ =
          (1 / 4 : ℝ) • τ a := fun a ↦ by
      rw [Finset.sum_eq_single a (fun _ _ hσ ↦ by simp [hσ]) (fun h ↦ absurd (Finset.mem_univ a) h)]
      simp
    simp only [Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero, perm4Eq_eq_true_iff,
      mul_add, add_smul, Finset.sum_add_distrib, hsum, pPos, t03, s03, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_add, add_mul, mul_add, one_mul, mul_one, map_mul, smul_smul]
    norm_num; abel
  have hD_expand : D = pPos * τ 1 * pPos + pPos * τ s12 * pPos - pPos * τ s01 * pPos -
      pPos * τ s02 * pPos - pPos * τ (s01 * s02) * pPos - pPos * τ (s02 * s01) * pPos +
      pPos * τ (s01 * s03 * s02) * pPos + pPos * τ (s02 * s03 * s01) * pPos := by
    have hterm : ∀ a b : Equiv.Perm (Fin 4), (2 : ℝ) • (pPos * τ a * pNeg * τ b * pPos) =
        pPos * τ (a * b) * pPos - pPos * τ (a * s03 * b) * pPos := fun a b ↦ by
      calc (2 : ℝ) • (pPos * τ a * pNeg * τ b * pPos)
          = pPos * τ a * ((2 : ℝ) • pNeg) * τ b * pPos := by
            simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
        _ = pPos * τ a * (1 - t03) * τ b * pPos := by
            rw [show (2 : ℝ) • pNeg = 1 - t03 by simp only [pNeg, smul_smul]; norm_num]
        _ = pPos * τ (a * b) * pPos - pPos * τ (a * s03 * b) * pPos := by
            simp only [t03, s03, map_mul]; noncomm_ring
    dsimp only [D]; rw [smul_add, hterm s01 s02, hterm s02 s01,
      show (1 : E →ₗ[ℝ] E) - t01 + (1 - t02) - (1 - t12) = 1 + t12 - t01 - t02 by abel, map_one]
    simp only [t01, t02, t12, s01, s02, s12]; noncomm_ring
  have hD_sum : D = ∑ σ : Equiv.Perm (Fin 4), ((1 / 4 : ℝ) * (coeffD4Z σ : ℝ)) • τ σ := by
    rw [hD_expand, hp_conj 1, hp_conj s12, hp_conj s01, hp_conj s02, hp_conj (s01 * s02),
      hp_conj (s02 * s01), hp_conj (s01 * s03 * s02), hp_conj (s02 * s03 * s01)]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← add_smul, ← sub_smul]
    refine Finset.sum_congr rfl fun σ _ ↦ congrArg (· • τ σ) ?_
    simp only [coeffD4Z, s03, s01, s02, s12, Int.cast_add, Int.cast_sub]; ring
  set qH : E →ₗ[ℝ] E := (1 / 8 : ℝ) • ∑ σ ∈ Finset.univ.filter (fun σ ↦ isH4 σ = true), τ σ
  set qG : E →ₗ[ℝ] E := (1 / 24 : ℝ) • ∑ σ ∈ Finset.univ.filter (fun _ ↦ true = true), τ σ
  obtain ⟨hqH_symm, hqH_mul⟩ := subgroup_avg_props τ hτ isH4 (fun _ h ↦ H4.inv_mem h)
    (fun _ _ h₁ h₂ ↦ H4.mul_mem h₁ h₂) (1 / 8)
  obtain ⟨hqG_symm, hqG_mul⟩ := subgroup_avg_props τ hτ (fun _ ↦ true) (fun _ _ ↦ rfl)
    (fun _ _ _ _ ↦ rfl) (1 / 24)
  have hqH_symm' : ∀ x y : E, ⟪qH x, y⟫_ℝ = ⟪x, qH y⟫_ℝ := hqH_symm
  have hqH_mul' : ∀ g, isH4 g = true → τ g * qH = qH := hqH_mul
  have hqG_symm' : ∀ x y : E, ⟪qG x, y⟫_ℝ = ⟪x, qG y⟫_ℝ := hqG_symm
  have hqG_mul' : ∀ g, τ g * qG = qG := fun g ↦ hqG_mul g rfl
  have hD_eq : D = (6 : ℝ) • (qH - qG) := by
    rw [hD_sum]
    have hqH : qH = ∑ σ : Equiv.Perm (Fin 4), (if isH4 σ = true then (1 / 8 : ℝ) else 0) • τ σ := by
      dsimp only [qH]; rw [Finset.smul_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun σ _ ↦ by split_ifs <;> simp
    have hqG : qG = ∑ σ : Equiv.Perm (Fin 4), (1 / 24 : ℝ) • τ σ := by
      dsimp only [qG]; simp [Finset.smul_sum]
    rw [hqH, hqG, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [coeffD4Z_eq_isH4 σ, ← sub_smul, smul_smul]; congr 1; cases isH4 σ <;> norm_num
  have hqH_sq : qH * qH = qH := by
    conv_lhs => rw [show qH = (1 / 8 : ℝ) • ∑ σ ∈ Finset.univ.filter (fun σ ↦ isH4 σ = true), τ σ
      from rfl]
    rw [Algebra.smul_mul_assoc, Finset.sum_mul,
      Finset.sum_congr rfl fun σ hσ ↦ hqH_mul' σ (Finset.mem_filter.mp hσ).2,
      Finset.sum_const, card_filter_H4, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; norm_num
  have hqH_qG : qH * qG = qG := by
    conv_lhs => rw [show qH = (1 / 8 : ℝ) • ∑ σ ∈ Finset.univ.filter (fun σ ↦ isH4 σ = true), τ σ
      from rfl]
    rw [Algebra.smul_mul_assoc, Finset.sum_mul, Finset.sum_congr rfl fun σ _ ↦ hqG_mul' σ,
      Finset.sum_const, card_filter_H4, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; norm_num
  have hqG_sq : qG * qG = qG := by
    conv_lhs => rw [show qG = (1 / 24 : ℝ) • ∑ σ ∈ Finset.univ.filter (fun _ ↦ true = true), τ σ
      from rfl]
    rw [Algebra.smul_mul_assoc, Finset.sum_mul, Finset.sum_congr rfl fun σ _ ↦ hqG_mul' σ,
      Finset.sum_const, show (Finset.univ.filter (fun _ : Equiv.Perm (Fin 4) ↦ true = true)).card
        = 24 by simpa using card_perm_fin4, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; norm_num
  have hqG_qH : qG * qH = qG := by
    ext x; refine ext_inner_right ℝ fun y ↦ ?_
    rw [mul_apply_eq_comp, hqG_symm', hqH_symm', ← mul_apply_eq_comp, hqH_qG, ← hqG_symm']
  have hproj : (qH - qG) * (qH - qG) = qH - qG := by
    rw [mul_sub, sub_mul, sub_mul, hqH_sq, hqH_qG, hqG_qH, hqG_sq]; abel
  have hsymm : ∀ x y : E, ⟪(qH - qG) x, y⟫_ℝ = ⟪x, (qH - qG) y⟫_ℝ := fun x y ↦ by
    simp only [LinearMap.sub_apply, inner_sub_left, inner_sub_right, hqH_symm', hqG_symm']
  rw [hD_eq, LinearMap.smul_apply, inner_smul_right,
    show ⟪w, (qH - qG) w⟫_ℝ = ‖(qH - qG) w‖ ^ 2 by
      rw [← real_inner_self_eq_norm_sq, hsymm, ← mul_apply_eq_comp, hproj]]
  positivity

/-! #### Inductive-step algebraic helpers for the octopus inequality -/

private lemma proj_identities {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T pPos pNeg : E →ₗ[ℝ] E} (hT_sq : T * T = 1) (hT_symm : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (hpPos : pPos = (1 / 2 : ℝ) • ((1 : E →ₗ[ℝ] E) + T))
    (hpNeg : pNeg = (1 / 2 : ℝ) • ((1 : E →ₗ[ℝ] E) - T)) :
    pPos + pNeg = 1 ∧ pPos * pPos = pPos ∧ pNeg * pNeg = pNeg ∧ pPos * pNeg = 0 ∧
      pNeg * pPos = 0 ∧ pPos * T = pPos ∧ T * pPos = pPos ∧ T * pNeg = -pNeg ∧
      (∀ x y, ⟪pPos x, y⟫_ℝ = ⟪x, pPos y⟫_ℝ) ∧ (∀ x y, ⟪pNeg x, y⟫_ℝ = ⟪x, pNeg y⟫_ℝ) := by
  subst hpPos hpNeg
  have hTT : ∀ x : E, T (T x) = x := fun x ↦ by
    simpa [mul_apply_eq_comp, one_apply_eq_self] using LinearMap.congr_fun hT_sq x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  all_goals first
    | (ext x; simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.zero_apply, one_apply_eq_self,
        map_smul, map_add, map_sub, hTT]; module)
    | simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, one_apply_eq_self,
        inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, conj_trivial, hT_symm]

private lemma octopus_stepA_quad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A T O : E →ₗ[ℝ] E} {C' cLast C : ℝ}
    (hC' : 0 < C') (hcLast : 0 < cLast) (hC_eq : C = C' + cLast)
    (hT_sq : T * T = 1) (hT_symm : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (hA_symm : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ)
    (hO_id : O = A + cLast • (1 - T) - (cLast / C) • (T * A * T)) (v : E) :
    let pPos : E →ₗ[ℝ] E := (1 / 2 : ℝ) • ((1 : E →ₗ[ℝ] E) + T)
    let pNeg : E →ₗ[ℝ] E := (1 / 2 : ℝ) • ((1 : E →ₗ[ℝ] E) - T)
    let M : E →ₗ[ℝ] E := pPos * A * pPos + pPos * A * pNeg + pNeg * A * pPos + (C' / 2 : ℝ) • pNeg
    let w : E := pPos v + ((C + cLast) / C') • pNeg v
    ⟪v, O v⟫_ℝ = (C' ^ 3 / (C * (C + cLast) ^ 2)) * ⟪w, A w⟫_ℝ +
        (4 * cLast * C' / (C + cLast) ^ 2) * ⟪w, M w⟫_ℝ := by
  intro pPos pNeg M w
  have hC_pos : 0 < C := by linarith
  have hK_pos : 0 < C + cLast := by linarith
  obtain ⟨hpPos_add_pNeg, hpPos_sq, hpNeg_sq, hpPos_pNeg, hpNeg_pPos, _, hT_pPos, hT_pNeg,
    hpPos_symm, hpNeg_symm⟩ := proj_identities (pPos := pPos) (pNeg := pNeg) hT_sq hT_symm rfl rfl
  let vp : E := pPos v; let vm : E := pNeg v; let lam : ℝ := (C + cLast) / C'
  have hvp_add_vm : vp + vm = v := by
    simpa only [LinearMap.add_apply, one_apply_eq_self] using LinearMap.congr_fun hpPos_add_pNeg v
  have hT_vp : T vp = vp := by change (T * pPos) v = pPos v; rw [hT_pPos]
  have hT_vm : T vm = -vm := by change (T * pNeg) v = -(pNeg v); rw [hT_pNeg]; rfl
  have hpPos_w : pPos w = vp := by
    simp only [w, map_add, map_smul, vp, ← mul_apply_eq_comp, hpPos_sq, hpPos_pNeg,
      LinearMap.zero_apply, smul_zero, add_zero]
  have hpNeg_w : pNeg w = lam • vm := by
    simp only [w, map_add, map_smul, vm, lam, ← mul_apply_eq_comp, hpNeg_pPos, hpNeg_sq,
      LinearMap.zero_apply, zero_add]
  set α := ⟪vp, A vp⟫_ℝ; set β := ⟪vp, A vm⟫_ℝ; set γ := ⟪vm, A vm⟫_ℝ; set δ := ⟪vm, vm⟫_ℝ
  have hβ' : ⟪vm, A vp⟫_ℝ = β := by rw [← hA_symm, real_inner_comm]
  have hvA : ⟪v, A v⟫_ℝ = α + 2 * β + γ := by
    conv_lhs => rw [← hvp_add_vm]
    simp only [map_add, inner_add_left, inner_add_right, hβ', α, β, γ]; ring
  have hvTAT : ⟪v, (T * A * T) v⟫_ℝ = α - 2 * β + γ := by
    have hTv : T v = vp - vm := by
      conv_lhs => rw [← hvp_add_vm]
      rw [map_add, hT_vp, hT_vm, sub_eq_add_neg]
    change ⟪v, T (A (T v))⟫_ℝ = _
    rw [← hT_symm, hTv, map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hβ']; ring
  have hv1T : ⟪v, (1 - T) v⟫_ℝ = 2 * δ := by
    have h1Tv : (1 - T) v = (2 : ℝ) • vm := by
      conv_lhs => rw [← hvp_add_vm]
      simp only [LinearMap.sub_apply, one_apply_eq_self, map_add, hT_vp, hT_vm]; module
    have horth : ⟪vp, vm⟫_ℝ = 0 := by
      change ⟪pPos v, pNeg v⟫_ℝ = 0
      rw [hpPos_symm, ← mul_apply_eq_comp, hpPos_pNeg, LinearMap.zero_apply, inner_zero_right]
    rw [h1Tv, inner_smul_right, ← hvp_add_vm, inner_add_left, horth, zero_add]
  have hvO : ⟪v, O v⟫_ℝ = (α + 2 * β + γ) + cLast * (2 * δ) - (cLast / C) * (α - 2 * β + γ) := by
    rw [hO_id, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
      hvA, hv1T, hvTAT]
  have hwA : ⟪w, A w⟫_ℝ = α + 2 * lam * β + lam ^ 2 * γ := by
    change ⟪vp + lam • vm, A (vp + lam • vm)⟫_ℝ = _
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, conj_trivial, hβ', α, β, γ]; ring
  have hwM : ⟪w, M w⟫_ℝ = α + 2 * lam * β + (C' / 2) * lam ^ 2 * δ := by
    have h1 : ⟪w, (pPos * A * pPos) w⟫_ℝ = α := by
      change ⟪w, pPos (A (pPos w))⟫_ℝ = α; rw [← hpPos_symm, hpPos_w]
    have h2 : ⟪w, (pPos * A * pNeg) w⟫_ℝ = lam * β := by
      change ⟪w, pPos (A (pNeg w))⟫_ℝ = lam * β
      rw [← hpPos_symm, hpPos_w, hpNeg_w, map_smul, inner_smul_right]
    have h3 : ⟪w, (pNeg * A * pPos) w⟫_ℝ = lam * β := by
      change ⟪w, pNeg (A (pPos w))⟫_ℝ = lam * β
      rw [← hpNeg_symm, hpNeg_w, hpPos_w, inner_smul_left, conj_trivial, hβ']
    have h4 : ⟪w, pNeg w⟫_ℝ = lam ^ 2 * δ := by
      rw [← hpNeg_sq, mul_apply_eq_comp, ← hpNeg_symm, hpNeg_w, inner_smul_left,
        inner_smul_right, conj_trivial]; ring
    simp only [M, LinearMap.add_apply, LinearMap.smul_apply, inner_add_right,
      inner_smul_right, h1, h2, h3, h4]; ring
  rw [hvO, hwA, hwM]; dsimp only [lam]; field_simp [hC'.ne', hC_pos.ne', hK_pos.ne']; rw [hC_eq]
  ring

private lemma octopus_stepB_nonneg {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ρ : Equiv.Perm (Fin (m + 2)) →* (E →ₗ[ℝ] E))
    (hρ : ∀ σ x y, ⟪ρ σ x, ρ σ y⟫_ℝ = ⟪x, y⟫_ℝ)
    {c' : Fin m → ℝ} (hc' : ∀ i, 0 ≤ c' i) (hC'_pos : 0 < ∑ i : Fin m, c' i) (w : E) :
    let z : Fin (m + 2) := 0; let lLast : Fin (m + 2) := Fin.last (m + 1)
    let leaf : Fin m → Fin (m + 2) := fun i ↦ i.castSucc.succ
    let L : Fin (m + 2) → Fin (m + 2) → (E →ₗ[ℝ] E) := fun a b ↦ 1 - ρ (Equiv.swap a b)
    let T : E →ₗ[ℝ] E := ρ (Equiv.swap z lLast)
    let pPos : E →ₗ[ℝ] E := (1 / 2 : ℝ) • ((1 : E →ₗ[ℝ] E) + T)
    let pNeg : E →ₗ[ℝ] E := (1 / 2 : ℝ) • ((1 : E →ₗ[ℝ] E) - T)
    let C' : ℝ := ∑ i : Fin m, c' i
    let A : E →ₗ[ℝ] E := (∑ i : Fin m, c' i • L z (leaf i)) -
      C'⁻¹ • ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
        (c' i * c' j) • L (leaf i) (leaf j)
    let M : E →ₗ[ℝ] E := pPos * A * pPos + pPos * A * pNeg + pNeg * A * pPos + (C' / 2 : ℝ) • pNeg
    (∀ x y : E, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) → 0 ≤ ⟪w, M w⟫_ℝ := by
  intro z lLast leaf L T pPos pNeg C' A M hA_symm
  have hC'_ne : C' ≠ 0 := hC'_pos.ne'
  have hT_sq : T * T = 1 := by simp only [T, ← map_mul, Equiv.swap_mul_self, map_one]
  obtain ⟨_, _, hpNeg_sq, hpPos_pNeg, _, hpPos_T, hT_pPos, _, hpPos_symm, hpNeg_symm⟩ :=
    proj_identities (pPos := pPos) (pNeg := pNeg) hT_sq (inner_rep_swap_symm ρ hρ z lLast) rfl rfl
  have hleaf_ne_z : ∀ i : Fin m, leaf i ≠ z := fun i ↦ Fin.succ_ne_zero _
  have hleaf_ne_last : ∀ i : Fin m, leaf i ≠ lLast := fun i h ↦ by
    have hv := congrArg Fin.val h; simp [leaf, lLast] at hv; omega
  have hzl : z ≠ lLast := fun h ↦ by have hv := congrArg Fin.val h; simp [z, lLast] at hv
  have hT_comm_leaf : ∀ i j : Fin m, T * L (leaf i) (leaf j) = L (leaf i) (leaf j) * T := by
    intro i j; have hperm := swap_comm_of_disjoint (hleaf_ne_z i).symm (hleaf_ne_z j).symm
      (hleaf_ne_last i).symm (hleaf_ne_last j).symm
    simp only [L, T, mul_sub, sub_mul, mul_one, one_mul, ← map_mul, hperm]
  let Ti : Fin m → (E →ₗ[ℝ] E) := fun i ↦ ρ (Equiv.swap z (leaf i))
  let S' : E →ₗ[ℝ] E := ∑ i : Fin m, c' i • Ti i
  let B : E →ₗ[ℝ] E := (C' / 2 : ℝ) • pNeg - pNeg * S' * pPos
  let Bs : E →ₗ[ℝ] E := (C' / 2 : ℝ) • pNeg - pPos * S' * pNeg
  have hS'_symm : ∀ x y : E, ⟪S' x, y⟫_ℝ = ⟪x, S' y⟫_ℝ := fun x y ↦ by
    simp only [S', Ti, LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, conj_trivial, inner_rep_swap_symm ρ hρ]
  have hB_adj : ∀ x y : E, ⟪Bs x, y⟫_ℝ = ⟪x, B y⟫_ℝ := fun x y ↦ by
    simp only [Bs, B, LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp,
      inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial,
      hpNeg_symm, hpPos_symm, hS'_symm]
  have hpPos_A_pNeg : pPos * A * pNeg = -(pPos * S' * pNeg) := by
    have hleaf_zero : ∀ i j : Fin m, pPos * L (leaf i) (leaf j) * pNeg = 0 := fun i j ↦ by
      have hcomm : pPos * L (leaf i) (leaf j) = L (leaf i) (leaf j) * pPos := by
        simp only [pPos, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, add_mul, mul_add,
          one_mul, mul_one, hT_comm_leaf]
      rw [hcomm, mul_assoc, hpPos_pNeg, mul_zero]
    have hA_alt : A = C' • (1 : E →ₗ[ℝ] E) - S' - C'⁻¹ • ∑ i : Fin m,
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j), (c' i * c' j) • L (leaf i) (leaf j) := by
      rw [← show ∑ i : Fin m, c' i • L z (leaf i) = C' • (1 : E →ₗ[ℝ] E) - S' by
        simp only [L, Ti, S', smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, C']]
    rw [hA_alt]; simp only [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      Finset.mul_sum, Finset.sum_mul, mul_one, hpPos_pNeg, hleaf_zero, smul_zero,
      Finset.sum_const_zero, sub_zero, zero_sub]
  have hpNeg_A_pPos : pNeg * A * pPos = -(pNeg * S' * pPos) := by
    ext x; refine ext_inner_right ℝ fun y ↦ ?_
    rw [LinearMap.neg_apply, inner_neg_left, mul_apply_eq_comp, mul_apply_eq_comp,
      mul_apply_eq_comp, mul_apply_eq_comp, hpNeg_symm, hA_symm, hpPos_symm,
      ← mul_apply_eq_comp, ← mul_apply_eq_comp, hpPos_A_pNeg, LinearMap.neg_apply,
      inner_neg_right, mul_apply_eq_comp, mul_apply_eq_comp, ← hpPos_symm, ← hS'_symm, ← hpNeg_symm]
  have hM_sub_BsB : M - (2 / C' : ℝ) • (Bs * B) =
      pPos * A * pPos - (2 / C' : ℝ) • (pPos * S' * pNeg * S' * pPos) := by
    have hmul : Bs * B = ((C' / 2) ^ 2 : ℝ) • pNeg - (C' / 2 : ℝ) • (pNeg * S' * pPos) -
        (C' / 2 : ℝ) • (pPos * S' * pNeg) + pPos * S' * pNeg * S' * pPos := by
      have h1 : pNeg * (pNeg * S' * pPos) = pNeg * S' * pPos := by
        rw [← mul_assoc, ← mul_assoc, hpNeg_sq]
      have h2 : pPos * S' * pNeg * pNeg = pPos * S' * pNeg := by rw [mul_assoc, hpNeg_sq]
      have h3 : pPos * S' * pNeg * (pNeg * S' * pPos) = pPos * S' * pNeg * S' * pPos := by
        calc pPos * S' * pNeg * (pNeg * S' * pPos) = pPos * S' * (pNeg * pNeg) * S' * pPos := by
              noncomm_ring
          _ = pPos * S' * pNeg * S' * pPos := by rw [hpNeg_sq]
      dsimp only [Bs, B]; simp only [sub_mul, mul_sub, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, smul_sub, smul_smul, hpNeg_sq, h1, h2, h3, sq]; abel
    have hBsB : (2 / C' : ℝ) • (Bs * B) = (C' / 2 : ℝ) • pNeg + pNeg * A * pPos + pPos * A * pNeg +
        (2 / C' : ℝ) • (pPos * S' * pNeg * S' * pPos) := by
      rw [hmul, hpPos_A_pNeg, hpNeg_A_pPos]; simp only [smul_add, smul_sub, smul_smul]
      rw [show (2 / C') * (C' / 2) ^ 2 = C' / 2 by field_simp [hC'_ne],
        show (2 / C') * (C' / 2) = 1 by field_simp [hC'_ne], one_smul, one_smul]; abel
    dsimp only [M]; rw [hBsB]; abel
  have hdiag_zero : ∀ i : Fin m,
      pPos * L z (leaf i) * pPos - (2 : ℝ) • (pPos * Ti i * pNeg * Ti i * pPos) = 0 := fun i ↦ by
    have hTi_sq : Ti i * Ti i = 1 := by simp only [Ti, ← map_mul, Equiv.swap_mul_self, map_one]
    have hbraid : Ti i * T * Ti i = T * Ti i * T := by
      simp only [Ti, T, ← map_mul, swap_braid (hleaf_ne_z i).symm hzl (hleaf_ne_last i)]
    have hterm : (2 : ℝ) • (pPos * Ti i * pNeg * Ti i * pPos) = pPos * L z (leaf i) * pPos := by
      calc (2 : ℝ) • (pPos * Ti i * pNeg * Ti i * pPos)
          = pPos * Ti i * ((2 : ℝ) • pNeg) * Ti i * pPos := by
            simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
        _ = pPos * Ti i * (1 - T) * Ti i * pPos := by
            rw [show (2 : ℝ) • pNeg = 1 - T by simp only [pNeg, smul_smul]; norm_num]
        _ = pPos * (Ti i * Ti i) * pPos - pPos * (Ti i * T * Ti i) * pPos := by noncomm_ring
        _ = pPos * 1 * pPos - (pPos * T) * Ti i * (T * pPos) := by rw [hTi_sq, hbraid]; noncomm_ring
        _ = pPos * L z (leaf i) * pPos := by rw [hpPos_T, hT_pPos]; simp only [L, Ti]; noncomm_ring
    rw [hterm, sub_self]
  let Dij : Fin m → Fin m → (E →ₗ[ℝ] E) := fun i j ↦
    pPos * (L z (leaf i) + L z (leaf j) - L (leaf i) (leaf j)) * pPos -
      (2 : ℝ) • (pPos * Ti i * pNeg * Ti j * pPos + pPos * Ti j * pNeg * Ti i * pPos)
  have hM_decomp : C' • (M - (2 / C' : ℝ) • (Bs * B)) =
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j), (c' i * c' j) • Dij i j := by
    rw [hM_sub_BsB, smul_sub, smul_smul, show C' * (2 / C') = 2 by field_simp [hC'_ne]]
    have hA_exp : C' • (pPos * A * pPos) =
        (∑ i : Fin m, (c' i * c' i) • (pPos * L z (leaf i) * pPos)) +
        ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
          (c' i * c' j) • (pPos * (L z (leaf i) + L z (leaf j) - L (leaf i) (leaf j)) * pPos) := by
      have h1 : C' • (pPos * A * pPos) =
          (∑ i : Fin m, ∑ j : Fin m, (c' i * c' j) • (pPos * L z (leaf j) * pPos)) -
            ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
              (c' i * c' j) • (pPos * L (leaf i) (leaf j) * pPos) := by
        dsimp only [A]; simp only [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
          Finset.mul_sum, Finset.sum_mul, smul_sub, smul_smul, mul_inv_cancel₀ hC'_ne, one_smul]
        congr 1; rw [show C' = ∑ i : Fin m, c' i from rfl, Finset.sum_smul]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ smul_smul _ _ _
      rw [h1, sum_fin_double_split, add_sub_assoc]; congr 1
      simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm (c' j) (c' i), ← smul_add, ← smul_sub]; congr 1; noncomm_ring
    have hS_exp : (2 : ℝ) • (pPos * S' * pNeg * S' * pPos) =
        (∑ i : Fin m, (c' i * c' i) • ((2 : ℝ) • (pPos * Ti i * pNeg * Ti i * pPos))) +
        ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
          (c' i * c' j) • ((2 : ℝ) • (pPos * Ti i * pNeg * Ti j * pPos +
            pPos * Ti j * pNeg * Ti i * pPos)) := by
      have h1 : pPos * S' * pNeg * S' * pPos =
          ∑ i : Fin m, ∑ j : Fin m, (c' i * c' j) • (pPos * Ti i * pNeg * Ti j * pPos) := by
        dsimp only [S']; simp only [Finset.mul_sum, Finset.sum_mul, Algebra.mul_smul_comm,
          Algebra.smul_mul_assoc]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_comm]
      rw [h1, sum_fin_double_split, smul_add, Finset.smul_sum, Finset.smul_sum]; congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _
      · refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm (c' j) (c' i), ← smul_add, smul_comm]
    rw [hA_exp, hS_exp, show ∀ a₁ a₂ b₁ b₂ : E →ₗ[ℝ] E, (a₁ + b₁) - (a₂ + b₂) =
        (a₁ - a₂) + (b₁ - b₂) from fun _ _ _ _ ↦ by abel]
    have hdiag_sum : (∑ i : Fin m, (c' i * c' i) • (pPos * L z (leaf i) * pPos)) -
        (∑ i : Fin m, (c' i * c' i) • ((2 : ℝ) • (pPos * Ti i * pNeg * Ti i * pPos))) = 0 := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [← smul_sub, hdiag_zero i, smul_zero]
    rw [hdiag_sum, zero_add]; simp only [← Finset.sum_sub_distrib, ← smul_sub, Dij]
  have hDij_nonneg : ∀ i j : Fin m, i < j → 0 ≤ ⟪w, Dij i j w⟫_ℝ := fun i j hij ↦ by
    have hij' : leaf i ≠ leaf j := fun h ↦
      hij.ne (Fin.castSucc_injective m (Fin.succ_injective _ h))
    let ι4 : Fin 4 ↪ Fin (m + 2) := ⟨![z, leaf i, leaf j, lLast], injective_vec4
      (hleaf_ne_z i).symm (hleaf_ne_z j).symm hzl hij' (hleaf_ne_last i) (hleaf_ne_last j)⟩
    let τ4 : Equiv.Perm (Fin 4) →* (E →ₗ[ℝ] E) := ρ.comp (Equiv.Perm.viaEmbeddingHom ι4)
    have h := four_point_D_nonneg τ4 (fun σ x y ↦ hρ _ x y) w
    dsimp only at h
    rw [show τ4 (Equiv.swap 0 3) = T by simp [τ4, viaEmbeddingHom_swap, ι4, T],
      show τ4 (Equiv.swap 0 1) = Ti i by simp [τ4, viaEmbeddingHom_swap, ι4, Ti],
      show τ4 (Equiv.swap 0 2) = Ti j by simp [τ4, viaEmbeddingHom_swap, ι4, Ti],
      show τ4 (Equiv.swap 1 2) = ρ (Equiv.swap (leaf i) (leaf j)) by
        simp [τ4, viaEmbeddingHom_swap, ι4]] at h
    exact h
  have hBsB_nonneg : 0 ≤ ⟪w, (Bs * B) w⟫_ℝ := by
    rw [mul_apply_eq_comp, real_inner_comm, hB_adj, real_inner_self_eq_norm_sq]; exact sq_nonneg _
  have hdiff_nonneg : 0 ≤ ⟪w, (M - (2 / C' : ℝ) • (Bs * B)) w⟫_ℝ := by
    have h1 : C' * ⟪w, (M - (2 / C' : ℝ) • (Bs * B)) w⟫_ℝ = ∑ i : Fin m,
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j), c' i * c' j * ⟪w, Dij i j w⟫_ℝ := by
      rw [← inner_smul_right, ← LinearMap.smul_apply, hM_decomp]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, inner_smul_right]
    have hsum_nn : 0 ≤ ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
        c' i * c' j * ⟪w, Dij i j w⟫_ℝ := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j hj ↦
      mul_nonneg (mul_nonneg (hc' i) (hc' j)) (hDij_nonneg i j (Finset.mem_filter.mp hj).2)
    nlinarith
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, inner_sub_right,
    inner_smul_right] at hdiff_nonneg
  linarith [mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC'_pos.le) hBsB_nonneg]

end OctopusHelpers

end ProbabilityTheory

end

section
noncomputable section

open scoped InnerProductSpace

namespace ProbabilityTheory

section OctopusInequality

/-- The Caputo–Liggett–Richthammer (2010) octopus inequality on `Fin (m + 1)` in denominator-free
form: for any orthogonal representation $\rho$ of $\mathfrak{S}_{\mathrm{Fin}\,(m + 1)}$ on a real
inner product space $E$ and any nonnegative weights $c \colon \mathrm{Fin}\,m \to [0, \infty)$,
\[
  \sum_{i < j} c_i c_j \langle v, (1 - \rho(i{+}1, j{+}1)) v \rangle
  \le \Bigl(\sum_i c_i\Bigr) \sum_i c_i \langle v, (1 - \rho(0, i{+}1)) v \rangle.
\] -/
theorem octopusInequality_fin {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : Equiv.Perm (Fin (m + 1)) →* (E →ₗ[ℝ] E))
    (hρ : ∀ σ x y, ⟪ρ σ x, ρ σ y⟫_ℝ = ⟪x, y⟫_ℝ)
    {c : Fin m → ℝ} (hc : ∀ i, 0 ≤ c i) (v : E) :
    ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
        c i * c j * ⟪v, (1 - ρ (Equiv.swap i.succ j.succ)) v⟫_ℝ ≤
      (∑ i : Fin m, c i) *
        ∑ i : Fin m, c i * ⟪v, (1 - ρ (Equiv.swap 0 i.succ)) v⟫_ℝ := by
  induction m generalizing E with
  | zero => simp
  | succ m ih =>
    let c' : Fin m → ℝ := fun i ↦ c i.castSucc; let cLast : ℝ := c (Fin.last m)
    let C' : ℝ := ∑ i : Fin m, c' i; let C : ℝ := ∑ i : Fin (m + 1), c i
    have hC_eq : C = C' + cLast := Fin.sum_univ_castSucc c
    have hc' : ∀ i : Fin m, 0 ≤ c' i := fun i ↦ hc i.castSucc
    have hcLast : 0 ≤ cLast := hc (Fin.last m)
    have hC'_nonneg : 0 ≤ C' := Finset.sum_nonneg fun i _ ↦ hc' i
    let ρ' : Equiv.Perm (Fin (m + 1)) →* (E →ₗ[ℝ] E) :=
      ρ.comp (Equiv.Perm.viaEmbeddingHom Fin.castSuccEmb)
    have hρ'_swap : ∀ u w : Fin (m + 1),
        ρ' (Equiv.swap u w) = ρ (Equiv.swap u.castSucc w.castSucc) := fun u w ↦ by
      simp [ρ', viaEmbeddingHom_swap]
    have hih : ∀ x : E,
        ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
            c' i * c' j * ⟪x, (1 - ρ (Equiv.swap i.castSucc.succ j.castSucc.succ)) x⟫_ℝ ≤
          C' * ∑ i : Fin m, c' i * ⟪x, (1 - ρ (Equiv.swap 0 i.castSucc.succ)) x⟫_ℝ := fun x ↦ by
      have h := ih ρ' (fun σ a b ↦ hρ _ a b) hc' x
      refine (le_of_eq ?_).trans (h.trans (le_of_eq ?_))
      · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [hρ'_swap, Fin.succ_castSucc, Fin.succ_castSucc]
      · exact congrArg (C' * ·) (Finset.sum_congr rfl fun i _ ↦ by
          rw [hρ'_swap, Fin.castSucc_zero, Fin.succ_castSucc])
    have hdouble_split :
        ∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ i < j),
            c i * c j * ⟪v, (1 - ρ (Equiv.swap i.succ j.succ)) v⟫_ℝ =
          (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
              c' i * c' j * ⟪v, (1 - ρ (Equiv.swap i.castSucc.succ j.castSucc.succ)) v⟫_ℝ) +
            ∑ i : Fin m, c' i * cLast *
              ⟪v, (1 - ρ (Equiv.swap i.castSucc.succ (Fin.last (m + 1)))) v⟫_ℝ := by
      rw [Fin.sum_univ_castSucc, show Finset.univ.filter (fun j : Fin (m + 1) ↦ Fin.last m < j) =
        ∅ by ext j; simp [not_lt.mpr (Fin.le_last j)], Finset.sum_empty, add_zero]
      have hinner : ∀ i : Fin m,
          ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ i.castSucc < j),
              c i.castSucc * c j * ⟪v, (1 - ρ (Equiv.swap i.castSucc.succ j.succ)) v⟫_ℝ =
            (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
                c' i * c' j * ⟪v, (1 - ρ (Equiv.swap i.castSucc.succ j.castSucc.succ)) v⟫_ℝ) +
              c' i * cLast *
                ⟪v, (1 - ρ (Equiv.swap i.castSucc.succ (Fin.last (m + 1)))) v⟫_ℝ := fun i ↦ by
        have hfilt : Finset.univ.filter (fun j : Fin (m + 1) ↦ i.castSucc < j) =
            insert (Fin.last m)
              ((Finset.univ.filter (fun j : Fin m ↦ i < j)).map Fin.castSuccEmb) := by
          ext j; refine Fin.lastCases (by simp [Fin.castSucc_lt_last])
            (fun k ↦ by simp [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_ne_last]) j
        rw [hfilt, Finset.sum_insert (by simp [Fin.castSucc_ne_last]), Finset.sum_map, add_comm]
        simp [c', cLast, Fin.succ_last]
      simp_rw [hinner, Finset.sum_add_distrib]
    have hstar_split : ∑ i : Fin (m + 1), c i * ⟪v, (1 - ρ (Equiv.swap 0 i.succ)) v⟫_ℝ =
        (∑ i : Fin m, c' i * ⟪v, (1 - ρ (Equiv.swap 0 i.castSucc.succ)) v⟫_ℝ) +
          cLast * ⟪v, (1 - ρ (Equiv.swap 0 (Fin.last (m + 1)))) v⟫_ℝ := by
      rw [Fin.sum_univ_castSucc]; simp [c', cLast, Fin.succ_last]
    rcases eq_or_lt_of_le hcLast with hcLast0 | hcLast_pos
    · rw [hdouble_split, hstar_split, show (∑ i : Fin (m + 1), c i) = C' + cLast from hC_eq,
        ← hcLast0, add_zero, zero_mul, add_zero]
      simp only [mul_zero, zero_mul, Finset.sum_const_zero, add_zero]; exact hih v
    rcases eq_or_lt_of_le hC'_nonneg with hC'0 | hC'_pos
    · have hc'0 : ∀ i : Fin m, c' i = 0 := fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hc' k).mp hC'0.symm i (Finset.mem_univ i)
      rw [hdouble_split, hstar_split, show (∑ i : Fin (m + 1), c i) = C' + cLast from hC_eq,
        ← hC'0, zero_add]; simp only [hc'0, zero_mul, Finset.sum_const_zero, zero_add]
      exact mul_nonneg hcLast (mul_nonneg hcLast (inner_one_sub_swap_nonneg ρ hρ _ _ v))
    have hC_pos : 0 < C := by linarith
    let z : Fin (m + 2) := 0; let lLast : Fin (m + 2) := Fin.last (m + 1)
    let leaf : Fin m → Fin (m + 2) := fun i ↦ i.castSucc.succ
    let L : Fin (m + 2) → Fin (m + 2) → (E →ₗ[ℝ] E) := fun a b ↦ 1 - ρ (Equiv.swap a b)
    let T : E →ₗ[ℝ] E := ρ (Equiv.swap z lLast)
    let A : E →ₗ[ℝ] E := (∑ i : Fin m, c' i • L z (leaf i)) -
      C'⁻¹ • ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
        (c' i * c' j) • L (leaf i) (leaf j)
    let O : E →ₗ[ℝ] E := (∑ i : Fin m, c' i • L z (leaf i)) + cLast • L z lLast -
      C⁻¹ • (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
        (c' i * c' j) • L (leaf i) (leaf j)) -
      C⁻¹ • ∑ i : Fin m, (c' i * cLast) • L (leaf i) lLast
    suffices hO_nonneg : 0 ≤ ⟪v, O v⟫_ℝ by
      have hOv : ⟪v, O v⟫_ℝ =
          (∑ i : Fin (m + 1), c i * ⟪v, (1 - ρ (Equiv.swap 0 i.succ)) v⟫_ℝ) -
            C⁻¹ * ∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ i < j),
              c i * c j * ⟪v, (1 - ρ (Equiv.swap i.succ j.succ)) v⟫_ℝ := by
        rw [hstar_split, hdouble_split]
        simp only [O, L, z, lLast, leaf, LinearMap.sub_apply, LinearMap.add_apply,
          LinearMap.sum_apply, LinearMap.smul_apply, inner_sub_right, inner_add_right,
          inner_sum, inner_smul_right]; ring
      rw [hOv, sub_nonneg, inv_mul_le_iff₀ hC_pos] at hO_nonneg; exact hO_nonneg
    have hT_sq : T * T = 1 := by simp only [T, ← map_mul, Equiv.swap_mul_self, map_one]
    have hleaf_ne_z : ∀ i : Fin m, leaf i ≠ z := fun i ↦ Fin.succ_ne_zero _
    have hleaf_ne_last : ∀ i : Fin m, leaf i ≠ lLast := fun i h ↦ by
      have hv := congrArg Fin.val h; simp [leaf, lLast] at hv; omega
    have hzl : z ≠ lLast := fun h ↦ by have hv := congrArg Fin.val h; simp [z, lLast] at hv
    have hT_conj_star : ∀ i : Fin m, T * L z (leaf i) * T = L (leaf i) lLast := fun i ↦ by
      have hperm := swap_conj_swap_left hzl (hleaf_ne_z i).symm (hleaf_ne_last i).symm
      calc T * L z (leaf i) * T = T * T - T * ρ (Equiv.swap z (leaf i)) * T := by
            simp only [L]; noncomm_ring
        _ = 1 - ρ (Equiv.swap z lLast * Equiv.swap z (leaf i) * Equiv.swap z lLast) := by
            rw [hT_sq]; simp only [T, map_mul]
        _ = L (leaf i) lLast := by rw [hperm]
    have hT_conj_leaf : ∀ i j : Fin m, T * L (leaf i) (leaf j) * T = L (leaf i) (leaf j) := by
      intro i j; have hperm := swap_comm_of_disjoint (hleaf_ne_z i).symm (hleaf_ne_z j).symm
        (hleaf_ne_last i).symm (hleaf_ne_last j).symm
      have hcomm : T * L (leaf i) (leaf j) = L (leaf i) (leaf j) * T := by
        simp only [L, T, mul_sub, sub_mul, mul_one, one_mul, ← map_mul, hperm]
      rw [hcomm, mul_assoc, hT_sq, mul_one]
    have hO_id : O = A + cLast • (1 - T) - (cLast / C) • (T * A * T) := by
      have hTAT : T * A * T = (∑ i : Fin m, c' i • L (leaf i) lLast) - C'⁻¹ • ∑ i : Fin m,
          ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
            (c' i * c' j) • L (leaf i) (leaf j) := by
        simp only [A, mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
          Finset.mul_sum, Finset.sum_mul, hT_conj_star, hT_conj_leaf]
      rw [hTAT]
      set X : E →ₗ[ℝ] E := ∑ i : Fin m, c' i • L z (leaf i)
      set Y : E →ₗ[ℝ] E := ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
        (c' i * c' j) • L (leaf i) (leaf j)
      have hZ : (cLast / C) • ∑ i : Fin m, c' i • L (leaf i) lLast =
          C⁻¹ • ∑ i : Fin m, (c' i * cLast) • L (leaf i) lLast := by
        rw [Finset.smul_sum, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, smul_smul]; congr 1; ring
      have hY : C⁻¹ • Y = C'⁻¹ • Y - ((cLast / C) * C'⁻¹) • Y := by
        rw [← sub_smul, show C'⁻¹ - (cLast / C) * C'⁻¹ = C⁻¹ by
          field_simp [hC'_pos.ne', hC_pos.ne']; linarith [hC_eq]]
      change X + cLast • (1 - T) - C⁻¹ • Y - C⁻¹ • ∑ i : Fin m, (c' i * cLast) • L (leaf i) lLast =
        (X - C'⁻¹ • Y) + cLast • (1 - T) -
          (cLast / C) • ((∑ i : Fin m, c' i • L (leaf i) lLast) - C'⁻¹ • Y)
      simp only [smul_sub, smul_smul, hZ, hY]; abel
    have hA_symm : ∀ x y : E, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ := fun x y ↦ by
      simp only [A, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply,
        inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, sum_inner, inner_sum,
        conj_trivial]
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦
          congrArg (c' i * ·) (inner_one_sub_swap_symm ρ hρ _ _ x y)
      · exact congrArg (C'⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          congrArg ((c' i * c' j) * ·) (inner_one_sub_swap_symm ρ hρ _ _ x y))
    have hA_nonneg : ∀ x : E, 0 ≤ ⟪x, A x⟫_ℝ := fun x ↦ by
      have hAx : ⟪x, A x⟫_ℝ =
          (∑ i : Fin m, c' i * ⟪x, (1 - ρ (Equiv.swap 0 i.castSucc.succ)) x⟫_ℝ) -
          C'⁻¹ * ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
            c' i * c' j * ⟪x, (1 - ρ (Equiv.swap i.castSucc.succ j.castSucc.succ)) x⟫_ℝ := by
        simp only [A, L, z, leaf, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply,
          inner_sub_right, inner_smul_right, inner_sum]
      rw [hAx, sub_nonneg, inv_mul_le_iff₀ hC'_pos]; exact hih x
    rw [octopus_stepA_quad hC'_pos hcLast_pos hC_eq hT_sq (inner_rep_swap_symm ρ hρ z lLast)
      hA_symm hO_id v]
    have hM_nn := octopus_stepB_nonneg ρ hρ hc' hC'_pos
      (((1 / 2 : ℝ) • ((1 : E →ₗ[ℝ] E) + T)) v +
        ((C + cLast) / C') • ((1 / 2 : ℝ) • ((1 : E →ₗ[ℝ] E) - T)) v) hA_symm
    exact add_nonneg (mul_nonneg (div_nonneg (pow_nonneg hC'_pos.le 3)
      (mul_nonneg hC_pos.le (sq_nonneg _))) (hA_nonneg _))
      (mul_nonneg (div_nonneg (by positivity) (sq_nonneg _)) hM_nn)

/-- Divided form of the Caputo–Liggett–Richthammer octopus inequality on `Fin (m + 1)` when the
total star weight $\sum_i c_i$ is strictly positive. -/
theorem octopusInequality_fin_div {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (ρ : Equiv.Perm (Fin (m + 1)) →* (E →ₗ[ℝ] E))
    (hρ : ∀ σ x y, ⟪ρ σ x, ρ σ y⟫_ℝ = ⟪x, y⟫_ℝ)
    {c : Fin m → ℝ} (hc : ∀ i, 0 ≤ c i) (hC : 0 < ∑ i : Fin m, c i) (v : E) :
    (∑ i : Fin m, c i)⁻¹ *
        ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
          c i * c j * ⟪v, (1 - ρ (Equiv.swap i.succ j.succ)) v⟫_ℝ ≤
      ∑ i : Fin m, c i * ⟪v, (1 - ρ (Equiv.swap 0 i.succ)) v⟫_ℝ := by
  rw [inv_mul_le_iff₀ hC]; exact octopusInequality_fin ρ hρ hc v

/-- General vertex-set form of the octopus inequality with arbitrary center vertex $v_0 \in V$
and unordered-pair (`Sym2`) summation over leaf pairs. -/
theorem octopusInequality_sym2 {V E : Type*} [Fintype V] [DecidableEq V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : Equiv.Perm V →* (E →ₗ[ℝ] E))
    (hρ : ∀ σ x y, ⟪ρ σ x, ρ σ y⟫_ℝ = ⟪x, y⟫_ℝ)
    (v₀ : V) {c : V → ℝ} (hc : ∀ x, x ≠ v₀ → 0 ≤ c x) (v : E) :
    ∑ e ∈ Finset.univ.filter (fun e : Sym2 V ↦ ¬ e.IsDiag ∧ v₀ ∉ e),
        Sym2.lift ⟨fun x y ↦ c x * c y, fun _ _ ↦ mul_comm _ _⟩ e *
          ⟪v, (1 - ρ (sym2Swap e)) v⟫_ℝ ≤
      (∑ x ∈ Finset.univ.erase v₀, c x) *
        ∑ x ∈ Finset.univ.erase v₀, c x * ⟪v, (1 - ρ (Equiv.swap v₀ x)) v⟫_ℝ := by
  set m := Fintype.card {x : V // x ≠ v₀}
  let eSub : Fin m ≃ {x : V // x ≠ v₀} := (Fintype.equivFin {x : V // x ≠ v₀}).symm
  let eV : Fin (m + 1) ≃ V :=
    { toFun := Fin.cases v₀ (fun i ↦ (eSub i).1)
      invFun := fun x ↦ if hx : x = v₀ then 0 else (eSub.symm ⟨x, hx⟩).succ
      left_inv := fun k ↦ Fin.cases (by simp) (fun i ↦ by simp [(eSub i).2]) k
      right_inv := fun x ↦ by by_cases hx : x = v₀ <;> [exact (by subst hx; simp); simp [hx]] }
  let ρ' : Equiv.Perm (Fin (m + 1)) →* (E →ₗ[ℝ] E) :=
    ρ.comp (Equiv.Perm.viaEmbeddingHom eV.toEmbedding)
  let c' : Fin m → ℝ := fun i ↦ c (eSub i).1
  have hfin := octopusInequality_fin ρ' (fun σ x y ↦ hρ _ x y) (fun i ↦ hc (eSub i).1 (eSub i).2) v
  have hsum_c : ∑ i : Fin m, c' i = ∑ x ∈ Finset.univ.erase v₀, c x :=
    Finset.sum_bij (fun i _ ↦ (eSub i).1)
      (fun i _ ↦ Finset.mem_erase.mpr ⟨(eSub i).2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ eSub.injective (Subtype.ext h))
      (fun x hx ↦ ⟨eSub.symm ⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, by simp⟩)
      (fun _ _ ↦ rfl)
  have hsum_star : ∑ i : Fin m, c' i * ⟪v, (1 - ρ' (Equiv.swap 0 i.succ)) v⟫_ℝ =
      ∑ x ∈ Finset.univ.erase v₀, c x * ⟪v, (1 - ρ (Equiv.swap v₀ x)) v⟫_ℝ :=
    Finset.sum_bij (fun i _ ↦ (eSub i).1)
      (fun i _ ↦ Finset.mem_erase.mpr ⟨(eSub i).2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ eSub.injective (Subtype.ext h))
      (fun x hx ↦ ⟨eSub.symm ⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, by simp⟩)
      (fun i _ ↦ by simp [ρ', viaEmbeddingHom_swap, eV, c'])
  have hsum_pairs : ∑ e ∈ Finset.univ.filter (fun e : Sym2 V ↦ ¬ e.IsDiag ∧ v₀ ∉ e),
        Sym2.lift ⟨fun x y ↦ c x * c y, fun _ _ ↦ mul_comm _ _⟩ e *
          ⟪v, (1 - ρ (sym2Swap e)) v⟫_ℝ =
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
        c' i * c' j * ⟪v, (1 - ρ' (Equiv.swap i.succ j.succ)) v⟫_ℝ := by
    symm; rw [Finset.sum_sigma' (Finset.univ : Finset (Fin m))
      (fun i ↦ Finset.univ.filter (fun j : Fin m ↦ i < j))
      (fun i j ↦ c' i * c' j * ⟪v, (1 - ρ' (Equiv.swap i.succ j.succ)) v⟫_ℝ)]
    refine Finset.sum_bij (fun p _ ↦ s((eSub p.1).1, (eSub p.2).1))
      (fun p hp ↦ by
        have hij : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · simp only [Sym2.mk_isDiag_iff]; exact fun h ↦ hij.ne (eSub.injective (Subtype.ext h))
        · simp only [Sym2.mem_iff, not_or]; exact ⟨(eSub p.1).2.symm, (eSub p.2).2.symm⟩)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ by
        have h1 : p₁.1 < p₁.2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).2
        have h2 : p₂.1 < p₂.2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).2
        rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Sigma.ext (eSub.injective (Subtype.ext ha))
            (heq_of_eq (eSub.injective (Subtype.ext hb)))
        · exact absurd (eSub.injective (Subtype.ext ha) ▸ eSub.injective (Subtype.ext hb) ▸ h2)
            (lt_asymm h1))
      (fun e he ↦ by
        obtain ⟨_, hnd, hv0⟩ := Finset.mem_filter.mp he
        induction e using Sym2.ind with
        | _ x y =>
          have hxy : x ≠ y := by simpa using hnd
          have hx0 : x ≠ v₀ := fun h ↦ hv0 (by simp [h])
          have hy0 : y ≠ v₀ := fun h ↦ hv0 (by simp [h])
          let ix := eSub.symm ⟨x, hx0⟩; let iy := eSub.symm ⟨y, hy0⟩
          have hne : ix ≠ iy := fun h ↦ hxy (by
            simpa [ix, iy] using congrArg (fun k ↦ (eSub k).1) h)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact ⟨⟨ix, iy⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩, by simp [ix, iy]⟩
          · exact ⟨⟨iy, ix⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩⟩, by simp [ix, iy, Sym2.eq_swap]⟩)
      (fun p _ ↦ by simp [ρ', viaEmbeddingHom_swap, eV, c', sym2Swap_mk])
  rw [hsum_pairs, ← hsum_c, ← hsum_star]; exact hfin

/-- Ordered double-sum form of the octopus inequality on a finite vertex set $V$ centered at
$v_0 \in V$. -/
theorem octopusInequality_sum_erase {V E : Type*} [Fintype V] [DecidableEq V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : Equiv.Perm V →* (E →ₗ[ℝ] E))
    (hρ : ∀ σ x y, ⟪ρ σ x, ρ σ y⟫_ℝ = ⟪x, y⟫_ℝ)
    (v₀ : V) {c : V → ℝ} (hc : ∀ x, x ≠ v₀ → 0 ≤ c x) (v : E) :
    ∑ x ∈ Finset.univ.erase v₀, ∑ y ∈ Finset.univ.erase v₀,
        c x * c y * ⟪v, (1 - ρ (Equiv.swap x y)) v⟫_ℝ ≤
      2 * (∑ x ∈ Finset.univ.erase v₀, c x) *
        ∑ x ∈ Finset.univ.erase v₀, c x * ⟪v, (1 - ρ (Equiv.swap v₀ x)) v⟫_ℝ := by
  let F : Sym2 V → ℝ := fun e ↦
    Sym2.lift ⟨fun x y ↦ c x * c y, fun _ _ ↦ mul_comm _ _⟩ e * ⟪v, (1 - ρ (sym2Swap e)) v⟫_ℝ
  have hdouble := sum_prod_eq_two_mul_sum_sym2 (Finset.univ.erase v₀)
    (fun e : Sym2 V ↦ ¬ e.IsDiag ∧ v₀ ∉ e)
    (fun x y hxy ↦ by simp [hxy, eq_comm]) (fun x ↦ by simp) F fun x ↦ by
    change c x * c x * ⟪v, (1 - ρ (sym2Swap s(x, x))) v⟫_ℝ = 0
    rw [sym2Swap_mk, Equiv.swap_self]; change c x * c x * ⟪v, (1 - ρ 1) v⟫_ℝ = 0; simp
  have hlhs : ∑ x ∈ Finset.univ.erase v₀, ∑ y ∈ Finset.univ.erase v₀,
        c x * c y * ⟪v, (1 - ρ (Equiv.swap x y)) v⟫_ℝ =
      ∑ x ∈ Finset.univ.erase v₀, ∑ y ∈ Finset.univ.erase v₀, F s(x, y) := by
    simp [F, sym2Swap_mk]
  rw [hlhs, hdouble, mul_assoc]
  exact mul_le_mul_of_nonneg_left (octopusInequality_sym2 ρ hρ v₀ hc v) (by norm_num)

/-- Complex unitary version of the Caputo–Liggett–Richthammer octopus inequality on any complex
inner product space $E$, obtained by restricting scalars to $\mathbb{R}$. -/
theorem octopusInequality_complex {V E : Type*} [Fintype V] [DecidableEq V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ρ : Equiv.Perm V →* (E →ₗ[ℂ] E))
    (hρ : ∀ σ x y, inner ℂ (ρ σ x) (ρ σ y) = inner ℂ x y)
    (v₀ : V) {c : V → ℝ} (hc : ∀ x, x ≠ v₀ → 0 ≤ c x) (v : E) :
    ∑ e ∈ Finset.univ.filter (fun e : Sym2 V ↦ ¬ e.IsDiag ∧ v₀ ∉ e),
        Sym2.lift ⟨fun x y ↦ c x * c y, fun _ _ ↦ mul_comm _ _⟩ e *
          (inner ℂ v ((1 - ρ (sym2Swap e)) v)).re ≤
      (∑ x ∈ Finset.univ.erase v₀, c x) *
        ∑ x ∈ Finset.univ.erase v₀, c x * (inner ℂ v ((1 - ρ (Equiv.swap v₀ x)) v)).re := by
  let _ : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  let ρR : Equiv.Perm V →* (E →ₗ[ℝ] E) :=
    { toFun := fun σ ↦ (ρ σ).restrictScalars ℝ
      map_one' := by ext x; simp
      map_mul' := fun σ τ ↦ by ext x; simp }
  have h := octopusInequality_sym2 ρR (fun σ x y ↦ by
    change (inner ℂ (ρ σ x) (ρ σ y)).re = (inner ℂ x y).re; rw [hρ]) v₀ hc v
  simpa only [ρR, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.sub_apply, Module.End.one_apply,
    LinearMap.coe_restrictScalars, real_inner_eq_re_inner, RCLike.re_to_complex] using h

/-- Sharpness witness for the octopus inequality on `Fin 3`: for the permutation representation on
$\mathbb{R}^3$ with unit weights $c \equiv 1$ and $v = (0, 1, -1)$, equality $4 = 4$ holds. -/
theorem octopusInequality_fin_three_eq_witness :
    let ρ : Equiv.Perm (Fin 3) →* (EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) :=
      { toFun := fun σ ↦
          ⟨⟨fun f ↦ WithLp.toLp 2 (fun x ↦ f (σ⁻¹ x)), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
        map_one' := by ext f x; rfl
        map_mul' := fun σ τ ↦ by ext f x; rfl }
    let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, -1]
    (∑ i : Fin 2, ∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ i < j),
        (1 : ℝ) * 1 * ⟪v, (1 - ρ (Equiv.swap i.succ j.succ)) v⟫_ℝ) =
      (∑ _i : Fin 2, (1 : ℝ)) *
        ∑ i : Fin 2, (1 : ℝ) * ⟪v, (1 - ρ (Equiv.swap 0 i.succ)) v⟫_ℝ := by
  intro ρ v
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
    show Finset.univ.filter (fun j : Fin 2 ↦ (0 : Fin 2) < j) = {1} by decide,
    show Finset.univ.filter (fun j : Fin 2 ↦ (1 : Fin 2) < j) = ∅ by decide,
    Finset.sum_singleton, Finset.sum_empty, add_zero]
  simp only [PiLp.inner_apply, Fin.sum_univ_three, LinearMap.sub_apply, Module.End.one_apply,
    PiLp.sub_apply, ρ, v]
  norm_num [Equiv.swap_apply_def, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
    show (1 : Fin 3) ≠ 2 by decide]

end OctopusInequality

/-! ### Kron reduction and Aldous's spectral-gap conjecture -/

section AldousConjecture

/-- Kron-reduced (Schur-complement) pair rates obtained by eliminating vertex `Fin.last m` from
a pair-rate function `q` on `Fin (m + 1)`. When the total incident weight $C = \sum_i q(m, i)$ is
zero, the added clique term vanishes cleanly since `0⁻¹ = 0`. -/
def kronReduceRate {m : ℕ} (q : Sym2 (Fin (m + 1)) → ℝ) (e : Sym2 (Fin m)) : ℝ :=
  q (e.map Fin.castSucc) +
    (∑ i : Fin m, q s(Fin.last m, i.castSucc))⁻¹ *
      Sym2.lift ⟨fun i j ↦ q s(Fin.last m, i.castSucc) * q s(Fin.last m, j.castSucc),
        fun _ _ ↦ mul_comm _ _⟩ e

theorem kronReduceRate_def {m : ℕ} (q : Sym2 (Fin (m + 1)) → ℝ) (e : Sym2 (Fin m)) :
    kronReduceRate q e = q (e.map Fin.castSucc) +
      (∑ i : Fin m, q s(Fin.last m, i.castSucc))⁻¹ *
        Sym2.lift ⟨fun i j ↦ q s(Fin.last m, i.castSucc) * q s(Fin.last m, j.castSucc),
          fun _ _ ↦ mul_comm _ _⟩ e := rfl

@[simp, grind =]
theorem kronReduceRate_mk {m : ℕ} (q : Sym2 (Fin (m + 1)) → ℝ) (i j : Fin m) :
    kronReduceRate q s(i, j) = q s(i.castSucc, j.castSucc) +
      (∑ k : Fin m, q s(Fin.last m, k.castSucc))⁻¹ *
        (q s(Fin.last m, i.castSucc) * q s(Fin.last m, j.castSucc)) := rfl

theorem kronReduceRate_nonneg {m : ℕ} {q : Sym2 (Fin (m + 1)) → ℝ}
    (hq : ∀ e : Sym2 (Fin (m + 1)), ¬ e.IsDiag → 0 ≤ q e)
    {e : Sym2 (Fin m)} (he : ¬ e.IsDiag) : 0 ≤ kronReduceRate q e := by
  have hc : ∀ k : Fin m, 0 ≤ q s(Fin.last m, k.castSucc) := fun k ↦
    hq s(Fin.last m, k.castSucc) (by simpa using (Fin.castSucc_ne_last k).symm)
  induction e using Sym2.ind with
  | _ i j =>
    rw [kronReduceRate_mk]
    exact add_nonneg (hq _ (by simpa [Fin.castSucc_inj] using he))
      (mul_nonneg (inv_nonneg.mpr (Finset.sum_nonneg fun k _ ↦ hc k)) (mul_nonneg (hc i) (hc j)))

private lemma sum_sym2_fin_succ {m : ℕ} (F : Sym2 (Fin (m + 1)) → ℝ)
    (hdiag : F s(Fin.last m, Fin.last m) = 0) :
    ∑ e : Sym2 (Fin (m + 1)), F e =
      (∑ e : Sym2 (Fin m), F (e.map Fin.castSucc)) +
        ∑ i : Fin m, F s(Fin.last m, i.castSucc) := by
  let emb : Sym2 (Fin m) ↪ Sym2 (Fin (m + 1)) :=
    ⟨Sym2.map Fin.castSucc, Sym2.map.injective (Fin.castSucc_injective m)⟩
  let starEmb : Fin m ↪ Sym2 (Fin (m + 1)) :=
    ⟨fun i ↦ s(Fin.last m, i.castSucc), fun i j h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Fin.castSucc_injective m h2
      · exact absurd h1.symm (Fin.castSucc_ne_last j)⟩
  have hpart : (Finset.univ : Finset (Sym2 (Fin (m + 1)))) =
      insert s(Fin.last m, Fin.last m) (Finset.univ.map emb ∪ Finset.univ.map starEmb) := by
    ext e; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_map,
      true_and, true_iff]
    induction e using Sym2.ind with
    | _ x y =>
      refine Fin.lastCases ?_ (fun i ↦ ?_) x <;> refine Fin.lastCases ?_ (fun j ↦ ?_) y
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨j, rfl⟩)
      · exact Or.inr (Or.inr ⟨i, Sym2.eq_swap⟩)
      · exact Or.inr (Or.inl ⟨s(i, j), rfl⟩)
  have hdisj : Disjoint (Finset.univ.map emb) (Finset.univ.map starEmb) := by
    rw [Finset.disjoint_left]; rintro _ h1 h2
    obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp h1; obtain ⟨k, _, hk⟩ := Finset.mem_map.mp h2
    induction e using Sym2.ind with
    | _ i j =>
      rcases Sym2.eq_iff.mp hk with ⟨h, _⟩ | ⟨h, _⟩ <;> exact Fin.castSucc_ne_last _ h.symm
  have hnotmem : s(Fin.last m, Fin.last m) ∉ Finset.univ.map emb ∪ Finset.univ.map starEmb := by
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and, not_or, not_exists]
    refine ⟨fun e he ↦ ?_, fun k hk ↦ ?_⟩
    · induction e using Sym2.ind with
      | _ i j => rcases Sym2.eq_iff.mp he with ⟨h, _⟩ | ⟨h, _⟩ <;> exact Fin.castSucc_ne_last _ h
    · rcases Sym2.eq_iff.mp hk with ⟨_, h⟩ | ⟨_, h⟩ <;> exact Fin.castSucc_ne_last k h
  conv_lhs => rw [hpart]
  rw [Finset.sum_insert hnotmem, hdiag, zero_add, Finset.sum_union hdisj, Finset.sum_map,
    Finset.sum_map]; rfl

private lemma rwSpectralGap_nonpos_of_isolated_last {m : ℕ} (hm : 1 ≤ m)
    {q : Sym2 (Fin (m + 1)) → ℝ} (hc0 : ∀ i : Fin m, q s(Fin.last m, i.castSucc) = 0) :
    rwSpectralGap q ≤ 0 := by
  let g : EuclideanSpace ℂ (Fin (m + 1)) :=
    WithLp.toLp 2 (Fin.lastCases (m : ℂ) (fun _ ↦ (-1 : ℂ)))
  have hg_orth : inner ℂ (constOne (Fin (m + 1))) g = 0 := by
    rw [inner_constOne_eq_sum, Fin.sum_univ_castSucc]; simp [g, add_comm]
  have hg_norm : 0 < ‖g‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    simp only [g, Fin.lastCases_last, Fin.lastCases_castSucc, norm_neg, norm_one, one_pow,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; positivity
  have hdir0 : (inner ℂ g (-rwGenerator q g)).re = 0 := by
    rw [re_inner_neg_rwGenerator_eq_sum_sym2]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      refine Fin.lastCases ?_ (fun i ↦ ?_) u <;> refine Fin.lastCases ?_ (fun j ↦ ?_) v
      · simp
      · rw [hc0 j, zero_mul]
      · rw [Sym2.eq_swap, hc0 i, zero_mul]
      · simp [g]
  have hle := markovSpectralGap_mul_norm_sq_le (rwGenerator q) hg_orth
  rw [← rwSpectralGap_def, hdir0] at hle; nlinarith

private lemma re_inner_eq_of_unit_eigenvector {Ω : Type*} [Fintype Ω]
    {A : Module.End ℂ (EuclideanSpace ℂ Ω)} {f : EuclideanSpace ℂ Ω} {μ : ℝ}
    (hf : ‖f‖ = 1) (heig : (-A) f = (μ : ℂ) • f) : (inner ℂ f (-A f)).re = μ := by
  rw [show -A f = (-A) f from rfl, heig, inner_smul_right, inner_self_eq_norm_sq_to_K, hf]; simp

/-- Schur-complement (Kron reduction) monotonicity of the random walk spectral gap:
eliminating vertex `Fin.last m` never decreases $\gamma^{\mathrm{RW}}$. -/
theorem rwSpectralGap_le_kronReduceRate {m : ℕ} (hm : 2 ≤ m)
    {q : Sym2 (Fin (m + 1)) → ℝ} (hq : ∀ e : Sym2 (Fin (m + 1)), ¬ e.IsDiag → 0 ≤ q e) :
    rwSpectralGap q ≤ rwSpectralGap (kronReduceRate q) := by
  set c : Fin m → ℝ := fun i ↦ q s(Fin.last m, i.castSucc)
  set C : ℝ := ∑ i : Fin m, c i
  have hc : ∀ i : Fin m, 0 ≤ c i := fun i ↦
    hq s(Fin.last m, i.castSucc) (by simpa using (Fin.castSucc_ne_last i).symm)
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun i _ ↦ hc i) with hC0 | hC_pos
  · exact (rwSpectralGap_nonpos_of_isolated_last (by omega) fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hc k).mp hC0.symm i (Finset.mem_univ i)).trans
      (rwSpectralGap_nonneg fun e he ↦ kronReduceRate_nonneg hq he)
  · have : Nontrivial (Fin m) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
    obtain ⟨u, hu_norm, hu_orth, hu_eig⟩ := exists_unit_eigenvector_markovSpectralGap
      (isSymmetric_rwGenerator (kronReduceRate q)) (rwGenerator_constOne (kronReduceRate q))
    rw [← rwSpectralGap_def] at hu_eig
    have hu_sum : ∑ i : Fin m, u i = 0 := by simpa [inner_constOne_eq_sum] using hu_orth
    let a : ℂ := ((C⁻¹ : ℝ) : ℂ) * ∑ i : Fin m, (c i : ℂ) * u i
    let uExt : EuclideanSpace ℂ (Fin (m + 1)) := WithLp.toLp 2 (Fin.lastCases a (fun i ↦ u i))
    let g : EuclideanSpace ℂ (Fin (m + 1)) :=
      uExt - ((a / ((m + 1 : ℕ) : ℂ)) • constOne (Fin (m + 1)))
    have hg_orth : inner ℂ (constOne (Fin (m + 1))) g = 0 := by
      rw [inner_constOne_eq_sum, Fin.sum_univ_castSucc]
      simp only [g, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, constOne_apply, mul_one,
        uExt, Fin.lastCases_castSucc, Fin.lastCases_last, Finset.sum_sub_distrib, hu_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, zero_sub]
      have hm1 : (((m + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero m)
      field_simp [hm1]; push_cast; ring
    have hg_norm : 1 ≤ ‖g‖ ^ 2 := by
      have huExt_sq : ‖uExt‖ ^ 2 = 1 + ‖a‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
        simp only [uExt, Fin.lastCases_castSucc, Fin.lastCases_last, ← EuclideanSpace.norm_sq_eq,
          hu_norm, one_pow]
      have hconst_sq : ‖constOne (Fin (m + 1))‖ ^ 2 = (m + 1 : ℝ) := by
        rw [EuclideanSpace.norm_sq_eq]; simp
      have hinner_uExt : inner ℂ (constOne (Fin (m + 1))) uExt = a := by
        rw [inner_constOne_eq_sum, Fin.sum_univ_castSucc]; simp [uExt, hu_sum]
      have hg_sq : ‖g‖ ^ 2 = ‖uExt‖ ^ 2 - ‖a‖ ^ 2 / (m + 1 : ℝ) := by
        have h := @norm_sub_sq ℂ _ _ _ _ uExt ((a / ((m + 1 : ℕ) : ℂ)) • constOne (Fin (m + 1)))
        rw [norm_smul, norm_div, Complex.norm_natCast, inner_smul_right, RCLike.re_to_complex,
          ← inner_conj_symm uExt (constOne (Fin (m + 1))), hinner_uExt] at h
        have hre : (a / ((m + 1 : ℕ) : ℂ) * (starRingEnd ℂ) a).re = ‖a‖ ^ 2 / (m + 1 : ℝ) := by
          rw [div_mul_eq_mul_div, mul_comm, ← Complex.normSq_eq_conj_mul_self,
            Complex.normSq_eq_norm_sq,
            show ((m + 1 : ℕ) : ℂ) = (((m + 1 : ℝ)) : ℂ) by push_cast; rfl,
            ← Complex.ofReal_div, Complex.ofReal_re]
        rw [hre, mul_pow, div_pow, hconst_sq] at h
        have hm1 : (0 : ℝ) < m + 1 := by positivity
        change ‖uExt - (a / ((m + 1 : ℕ) : ℂ)) • constOne (Fin (m + 1))‖ ^ 2 = _
        have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
        rw [hcast] at h; field_simp [hm1.ne'] at h ⊢; linarith
      rw [hg_sq, huExt_sq]
      linarith [div_le_self (sq_nonneg ‖a‖) (by linarith : (1 : ℝ) ≤ m + 1)]
    have hstar_var : ∑ i : Fin m, c i * ‖u i - a‖ ^ 2 = C⁻¹ * ∑ e : Sym2 (Fin m),
        Sym2.lift ⟨fun i j ↦ c i * c j, fun _ _ ↦ mul_comm _ _⟩ e * sym2DiffNormSq u e := by
      have hdouble : ∑ i : Fin m, ∑ j : Fin m, c i * c j * ‖u i - u j‖ ^ 2 =
          2 * C * ∑ i : Fin m, c i * ‖u i - a‖ ^ 2 := by
        have hcsum : ∑ i : Fin m, (c i : ℂ) * (u i - a) = 0 := by
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, a]
          rw [← Complex.ofReal_sum, show ∑ i : Fin m, c i = C from rfl,
            ← mul_assoc, mul_comm (C : ℂ) ((C⁻¹ : ℝ) : ℂ), ← Complex.ofReal_mul,
            inv_mul_cancel₀ hC_pos.ne', Complex.ofReal_one, one_mul, sub_self]
        have hcross : ∑ i : Fin m, ∑ j : Fin m,
            c i * c j * (inner ℂ (u i - a) (u j - a)).re = 0 := by
          have h0 : inner ℂ (∑ i : Fin m, (c i : ℂ) • (u i - a))
              (∑ j : Fin m, (c j : ℂ) • (u j - a)) = 0 := by
            simp only [smul_eq_mul, hcsum, inner_zero_left]
          have hre := congrArg Complex.re h0
          simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
            Complex.re_sum, Complex.re_ofReal_mul, Complex.zero_re] at hre
          simp_rw [Finset.mul_sum] at hre; rw [Finset.sum_comm] at hre
          rw [← hre]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        have hexp : ∀ i j : Fin m, ‖u i - u j‖ ^ 2 =
            ‖u i - a‖ ^ 2 + ‖u j - a‖ ^ 2 - 2 * (inner ℂ (u i - a) (u j - a)).re := fun i j ↦ by
          rw [show u i - u j = (u i - a) - (u j - a) by ring, @norm_sub_sq ℂ _ _ _ _,
            RCLike.re_to_complex]; ring
        simp_rw [hexp, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have h1 : ∑ i : Fin m, ∑ j : Fin m, c i * c j * ‖u i - a‖ ^ 2 =
            C * ∑ i : Fin m, c i * ‖u i - a‖ ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [show ∑ j : Fin m, c i * c j * ‖u i - a‖ ^ 2 =
            (∑ j : Fin m, c j) * (c i * ‖u i - a‖ ^ 2) by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
        have h2 : ∑ i : Fin m, ∑ j : Fin m, c i * c j * ‖u j - a‖ ^ 2 =
            C * ∑ j : Fin m, c j * ‖u j - a‖ ^ 2 := by
          rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [show ∑ i : Fin m, c i * c j * ‖u j - a‖ ^ 2 =
            (∑ i : Fin m, c i) * (c j * ‖u j - a‖ ^ 2) by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring]
        have h3 : ∑ i : Fin m, ∑ j : Fin m,
            c i * c j * (2 * (inner ℂ (u i - a) (u j - a)).re) = 0 := by
          rw [show ∑ i : Fin m, ∑ j : Fin m, c i * c j * (2 * (inner ℂ (u i - a) (u j - a)).re) =
              2 * ∑ i : Fin m, ∑ j : Fin m, c i * c j * (inner ℂ (u i - a) (u j - a)).re by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring, hcross, mul_zero]
        rw [h1, h2, h3]; ring
      let F : Sym2 (Fin m) → ℝ := fun e ↦
        Sym2.lift ⟨fun i j ↦ c i * c j, fun _ _ ↦ mul_comm _ _⟩ e * sym2DiffNormSq u e
      have hsym2 : ∑ i : Fin m, ∑ j : Fin m, c i * c j * ‖u i - u j‖ ^ 2 =
          2 * ∑ e : Sym2 (Fin m), F e := by
        have hd := sum_prod_eq_two_mul_sum_sym2 (Finset.univ : Finset (Fin m))
          (fun e : Sym2 (Fin m) ↦ ¬ e.IsDiag) (fun x y hxy ↦ by simp [hxy]) (fun x ↦ by simp)
          F fun i ↦ by simp [F]
        refine (by simp [F] : _ = ∑ x : Fin m, ∑ y : Fin m, F s(x, y)).trans (hd.trans ?_)
        congr 1; refine Finset.sum_subset (Finset.filter_subset _ _) fun e _ he ↦ ?_
        have hdg : e.IsDiag := by simpa using he
        induction e using Sym2.ind with | _ i j => simp_all [F]
      have heq : C * ∑ i : Fin m, c i * ‖u i - a‖ ^ 2 = ∑ e : Sym2 (Fin m), F e := by linarith
      rw [← heq, inv_mul_cancel_left₀ hC_pos.ne']
    have hdir_eq : (inner ℂ g (-rwGenerator q g)).re =
        (inner ℂ u (-rwGenerator (kronReduceRate q) u)).re := by
      have hshift : ∀ e : Sym2 (Fin (m + 1)), sym2DiffNormSq g e = sym2DiffNormSq uExt e :=
        fun e ↦ by induction e using Sym2.ind with | _ x y => simp [g, sub_sub_sub_cancel_right]
      rw [re_inner_neg_rwGenerator_eq_sum_sym2, re_inner_neg_rwGenerator_eq_sum_sym2]
      simp_rw [hshift]
      rw [sum_sym2_fin_succ (fun e ↦ q e * sym2DiffNormSq uExt e) (by simp)]
      have h1 : ∑ e : Sym2 (Fin m),
            q (e.map Fin.castSucc) * sym2DiffNormSq uExt (e.map Fin.castSucc) =
          ∑ e : Sym2 (Fin m), q (e.map Fin.castSucc) * sym2DiffNormSq u e :=
        Finset.sum_congr rfl fun e _ ↦ by
          induction e using Sym2.ind with | _ i j => simp [uExt]
      have h2 : ∑ i : Fin m, q s(Fin.last m, i.castSucc) *
            sym2DiffNormSq uExt s(Fin.last m, i.castSucc) =
          ∑ i : Fin m, c i * ‖u i - a‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by
          simp only [sym2DiffNormSq_mk, uExt, Fin.lastCases_last, Fin.lastCases_castSucc, c,
            norm_sub_rev]
      rw [h1, h2, hstar_var, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ ↦ by rw [kronReduceRate_def]; ring
    have hu_ray := re_inner_eq_of_unit_eigenvector hu_norm hu_eig
    have hle := markovSpectralGap_mul_norm_sq_le (rwGenerator q) hg_orth
    rw [← rwSpectralGap_def, hdir_eq, hu_ray] at hle
    have hnn : 0 ≤ rwSpectralGap q := rwSpectralGap_nonneg hq
    nlinarith

private lemma finset_univ_erase_last (m : ℕ) :
    (Finset.univ : Finset (Fin (m + 1))).erase (Fin.last m) = Finset.univ.map Fin.castSuccEmb := by
  ext x; refine Fin.lastCases (by simp [Fin.castSucc_ne_last])
    (fun i ↦ by simp [Fin.castSucc_ne_last]) x

private lemma satisfiesAldousCondition_fin :
    ∀ {n : ℕ} {q : Sym2 (Fin n) → ℝ},
      (∀ e : Sym2 (Fin n), ¬ e.IsDiag → 0 ≤ q e) → SatisfiesAldousCondition q
  | 0, _, _ => satisfiesAldousCondition_of_subsingleton _
  | 1, _, _ => satisfiesAldousCondition_of_subsingleton _
  | 2, q, _ => satisfiesAldousCondition_fin_two q
  | m + 3, q, hq => by
    rw [satisfiesAldousCondition_iff_le]
    have hnt_perm : Nontrivial (Equiv.Perm (Fin (m + 3))) :=
      ⟨⟨1, Equiv.swap 0 1, fun h ↦ by have h0 := Equiv.congr_fun h 0; simp at h0⟩⟩
    obtain ⟨f, hf_norm, hf_orth, hf_eig⟩ := exists_unit_eigenvector_markovSpectralGap
      (isSymmetric_ipGenerator q) (ipGenerator_constOne q)
    rw [← ipSpectralGap_def] at hf_eig
    by_cases hproj : ∃ k : Fin (m + 3), LinearMap.adjoint (permEvalLift k) f ≠ 0
    · obtain ⟨k, hk⟩ := hproj
      let g := LinearMap.adjoint (permEvalLift k) f
      have hg_orth : inner ℂ (constOne (Fin (m + 3))) g = 0 := by
        rw [LinearMap.adjoint_inner_right, permEvalLift_constOne, hf_orth]
      have hg_eig : (-rwGenerator q) g = (ipSpectralGap q : ℂ) • g := by
        change -(rwGenerator q (LinearMap.adjoint (permEvalLift k) f)) = _
        rw [← LinearMap.comp_apply, rwGenerator_comp_adjoint_permEvalLift, LinearMap.comp_apply,
          ← map_neg, show -ipGenerator q f = (-ipGenerator q) f from rfl, hf_eig, map_smul]
      have hle := markovSpectralGap_mul_norm_sq_le (rwGenerator q) hg_orth
      rw [← rwSpectralGap_def, show -rwGenerator q g = (-rwGenerator q) g from rfl,
        hg_eig, inner_smul_right, inner_self_eq_norm_sq_to_K] at hle
      simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.ofReal_re] at hle
      exact le_of_mul_le_mul_right hle (sq_pos_of_pos (norm_pos_iff.mpr hk))
    · push Not at hproj
      let m' := m + 2
      set c : Fin m' → ℝ := fun i ↦ q s(Fin.last m', i.castSucc)
      set C : ℝ := ∑ i : Fin m', c i
      have hc : ∀ i : Fin m', 0 ≤ c i := fun i ↦
        hq s(Fin.last m', i.castSucc) (by simpa using (Fin.castSucc_ne_last i).symm)
      rcases eq_or_lt_of_le (Finset.sum_nonneg fun i _ ↦ hc i) with hC0 | hC_pos
      · exact (rwSpectralGap_nonpos_of_isolated_last (by omega) fun i ↦
          (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hc k).mp hC0.symm i (Finset.mem_univ i)).trans
          (ipSpectralGap_nonneg hq)
      · let slice : Fin (m' + 1) → EuclideanSpace ℂ (Equiv.Perm (Fin m')) :=
          fun k ↦ WithLp.toLp 2 (fun τ ↦ f (permFiberEquiv m' (k, τ)))
        have hslice_orth : ∀ k : Fin (m' + 1),
            inner ℂ (constOne (Equiv.Perm (Fin m'))) (slice k) = 0 := fun k ↦ by
          rw [inner_constOne_eq_sum]
          have h0 : (LinearMap.adjoint (permEvalLift k) f) (Fin.last m') = 0 := by rw [hproj k]; rfl
          rw [adjoint_permEvalLift_apply] at h0; rw [← h0]
          refine Finset.sum_bij (fun τ _ ↦ permFiberEquiv m' (k, τ))
            (fun τ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Equiv.Perm.mul_apply]⟩)
            (fun _ _ _ _ heq ↦ congr_arg Prod.snd ((permFiberEquiv m').injective heq))
            (fun σ hσ ↦ ⟨((permFiberEquiv m').symm σ).2, Finset.mem_univ _, ?_⟩) (fun _ _ ↦ rfl)
          have hσk : σ⁻¹ (Fin.last m') = k := by
            rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact (Finset.mem_filter.mp hσ).2.symm
          calc permFiberEquiv m' (k, ((permFiberEquiv m').symm σ).2)
              = permFiberEquiv m' ((permFiberEquiv m').symm σ) := by
                congr 1; exact Prod.ext hσk.symm rfl
            _ = σ := (permFiberEquiv m').apply_symm_apply σ
        have hslice_norm : ∑ k : Fin (m' + 1), ‖slice k‖ ^ 2 = 1 := by
          simp_rw [EuclideanSpace.norm_sq_eq]
          change ∑ k : Fin (m' + 1), ∑ τ : Equiv.Perm (Fin m'),
            ‖f (permFiberEquiv m' (k, τ))‖ ^ 2 = 1
          rw [← Fintype.sum_prod_type', Equiv.sum_comp (permFiberEquiv m') (fun σ ↦ ‖f σ‖ ^ 2),
            ← EuclideanSpace.norm_sq_eq, hf_norm, one_pow]
        have hslice_dir : ∀ e : Sym2 (Fin m'),
            (inner ℂ f (-permLeftRegLap (sym2Swap (e.map Fin.castSucc)) f)).re =
              ∑ k : Fin (m' + 1),
                (inner ℂ (slice k) (-permLeftRegLap (sym2Swap e) (slice k))).re := by
          intro e; simp_rw [re_inner_neg_permLeftRegLap_eq_half_sum, ← Finset.mul_sum]; congr 1
          rw [← Equiv.sum_comp (permFiberEquiv m'), Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
          rw [show (sym2Swap (e.map Fin.castSucc))⁻¹ * permFiberEquiv m' (k, τ) =
            permFiberEquiv m' (k, (sym2Swap e)⁻¹ * τ) by
            rw [permFiberEquiv_apply, permFiberEquiv_apply, ← extendPermLast_sym2Swap,
              ← extendPermLast_inv, ← mul_assoc, ← extendPermLast_mul]]
        have hray : (inner ℂ f (-ipGenerator q f)).re = ipSpectralGap q :=
          re_inner_eq_of_unit_eigenvector hf_norm hf_eig
        let ρC : Equiv.Perm (Fin (m' + 1)) →*
            (EuclideanSpace ℂ (Equiv.Perm (Fin (m' + 1))) →ₗ[ℂ]
              EuclideanSpace ℂ (Equiv.Perm (Fin (m' + 1)))) :=
          ⟨⟨permLeftRegRep, permLeftRegRep_one⟩, permLeftRegRep_mul⟩
        have hswap_lap : ∀ u v : Fin (m' + 1),
            (inner ℂ f ((1 - ρC (Equiv.swap u v)) f)).re =
              (inner ℂ f (-permLeftRegLap (Equiv.swap u v) f)).re := fun u v ↦ by
          rw [show (1 - ρC (Equiv.swap u v)) f = -permLeftRegLap (Equiv.swap u v) f by
            ext σ; simp [permLeftRegLap_apply, ρC, Equiv.swap_inv]; ring]
        have hsym2_lap : ∀ e : Sym2 (Fin (m' + 1)),
            (inner ℂ f ((1 - ρC (sym2Swap e)) f)).re =
              (inner ℂ f (-permLeftRegLap (sym2Swap e) f)).re := fun e ↦ by
          induction e using Sym2.ind with | _ u v => rw [sym2Swap_mk, hswap_lap]
        let cExt : Fin (m' + 1) → ℝ := Fin.lastCases 0 c
        have hoct := octopusInequality_complex ρC inner_permLeftRegRep_eq (Fin.last m')
          (c := cExt) (fun x hx ↦ by
            refine Fin.lastCases (fun h ↦ absurd rfl h) (fun i _ ↦ ?_) x hx
            simpa [cExt] using hc i) f
        have hsum_cExt : ∑ x ∈ Finset.univ.erase (Fin.last m'), cExt x = C := by
          rw [finset_univ_erase_last, Finset.sum_map]; simp [cExt, C]
        have hstar_eq : ∑ x ∈ Finset.univ.erase (Fin.last m'),
              cExt x * (inner ℂ f ((1 - ρC (Equiv.swap (Fin.last m') x)) f)).re =
            ∑ i : Fin m', c i *
              (inner ℂ f (-permLeftRegLap (sym2Swap s(Fin.last m', i.castSucc)) f)).re := by
          rw [finset_univ_erase_last, Finset.sum_map]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [sym2Swap_mk, hswap_lap]; simp [cExt]
        have hpair_eq : ∑ e ∈ Finset.univ.filter (fun e : Sym2 (Fin (m' + 1)) ↦
              ¬ e.IsDiag ∧ Fin.last m' ∉ e),
              Sym2.lift ⟨fun x y ↦ cExt x * cExt y, fun _ _ ↦ mul_comm _ _⟩ e *
                (inner ℂ f ((1 - ρC (sym2Swap e)) f)).re =
            ∑ e : Sym2 (Fin m'),
              Sym2.lift ⟨fun i j ↦ c i * c j, fun _ _ ↦ mul_comm _ _⟩ e *
                (inner ℂ f (-permLeftRegLap (sym2Swap (e.map Fin.castSucc)) f)).re := by
          symm
          rw [← Finset.sum_subset (Finset.filter_subset (fun e : Sym2 (Fin m') ↦ ¬ e.IsDiag) _)
            (fun e _ he ↦ by
              have hd : e.IsDiag := by simpa using he
              have hd' : (e.map Fin.castSucc).IsDiag := by
                induction e using Sym2.ind with | _ i j => simp_all
              simp [sym2Swap_of_isDiag hd'])]
          refine Finset.sum_bij (fun e _ ↦ e.map Fin.castSucc)
            (fun e he ↦ by
              induction e using Sym2.ind with
              | _ i j =>
                have hij : i ≠ j := by simpa using (Finset.mem_filter.mp he).2
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.castSucc_inj, hij],
                  by simp [Sym2.mem_iff, (Fin.castSucc_ne_last i).symm,
                    (Fin.castSucc_ne_last j).symm]⟩)
            (fun _ _ _ _ h ↦ Sym2.map.injective (Fin.castSucc_injective m') h)
            (fun e he ↦ by
              obtain ⟨_, hnd, hlast⟩ := Finset.mem_filter.mp he
              induction e using Sym2.ind with
              | _ x y =>
                have hx : x ≠ Fin.last m' := fun h ↦ hlast (by simp [h])
                have hy : y ≠ Fin.last m' := fun h ↦ hlast (by simp [h])
                let ix : Fin m' := ⟨x.val, Fin.val_lt_last hx⟩
                let iy : Fin m' := ⟨y.val, Fin.val_lt_last hy⟩
                refine ⟨s(ix, iy), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hd ↦ ?_⟩, ?_⟩
                · have hix : ix = iy := Sym2.mk_isDiag_iff.mp hd
                  have hxy : x = y := Fin.ext (congrArg (fun k : Fin m' ↦ k.val) hix)
                  exact hnd (by simp [hxy])
                · simp [Sym2.map_mk, show ix.castSucc = x from Fin.ext rfl,
                    show iy.castSucc = y from Fin.ext rfl])
            (fun e _ ↦ by induction e using Sym2.ind with | _ i j => rw [hsym2_lap]; simp [cExt])
        rw [hsum_cExt, hstar_eq, hpair_eq] at hoct
        have hstep_oct : ∑ e : Sym2 (Fin m'), kronReduceRate q e *
              (inner ℂ f (-permLeftRegLap (sym2Swap (e.map Fin.castSucc)) f)).re ≤
            ipSpectralGap q := by
          rw [← hray, re_inner_neg_ipGenerator_eq_sum_sym2,
            sum_sym2_fin_succ (fun e ↦ q e * (inner ℂ f (-permLeftRegLap (sym2Swap e) f)).re)
              (by rw [sym2Swap_of_isDiag (by simp : (s(Fin.last m', Fin.last m')).IsDiag)]; simp)]
          simp_rw [kronReduceRate_def, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
          have hoct' : C⁻¹ * ∑ e : Sym2 (Fin m'),
                Sym2.lift ⟨fun i j ↦ c i * c j, fun _ _ ↦ mul_comm _ _⟩ e *
                  (inner ℂ f (-permLeftRegLap (sym2Swap (e.map Fin.castSucc)) f)).re ≤
              ∑ i : Fin m', c i *
                (inner ℂ f (-permLeftRegLap (sym2Swap s(Fin.last m', i.castSucc)) f)).re := by
            rw [inv_mul_le_iff₀ hC_pos]; exact hoct
          linarith
        have hstep_slice : ∑ k : Fin (m' + 1),
              (inner ℂ (slice k) (-ipGenerator (kronReduceRate q) (slice k))).re =
            ∑ e : Sym2 (Fin m'), kronReduceRate q e *
              (inner ℂ f (-permLeftRegLap (sym2Swap (e.map Fin.castSucc)) f)).re := by
          simp_rw [re_inner_neg_ipGenerator_eq_sum_sym2, hslice_dir, Finset.mul_sum]
          exact Finset.sum_comm
        have hstep_gap : ipSpectralGap (kronReduceRate q) ≤
            ∑ k : Fin (m' + 1),
              (inner ℂ (slice k) (-ipGenerator (kronReduceRate q) (slice k))).re := by
          calc ipSpectralGap (kronReduceRate q)
              = ipSpectralGap (kronReduceRate q) * ∑ k : Fin (m' + 1), ‖slice k‖ ^ 2 := by
                rw [hslice_norm, mul_one]
            _ = ∑ k : Fin (m' + 1), ipSpectralGap (kronReduceRate q) * ‖slice k‖ ^ 2 :=
                Finset.mul_sum _ _ _
            _ ≤ ∑ k : Fin (m' + 1),
                (inner ℂ (slice k) (-ipGenerator (kronReduceRate q) (slice k))).re :=
                Finset.sum_le_sum fun k _ ↦ by
                  rw [ipSpectralGap_def]
                  exact markovSpectralGap_mul_norm_sq_le (ipGenerator (kronReduceRate q))
                    (hslice_orth k)
        have hih : SatisfiesAldousCondition (kronReduceRate q) :=
          satisfiesAldousCondition_fin (fun e he ↦ kronReduceRate_nonneg hq he)
        have hmon := rwSpectralGap_le_kronReduceRate (by omega : 2 ≤ m') hq
        linarith [hih.symm]

/-- Caputo–Liggett–Richthammer (2010) proof of Aldous's spectral-gap conjecture: every
nonnegative symmetric pair-rate function on any finite vertex set satisfies Aldous's condition
$\gamma^{\mathrm{IP}}(q) = \gamma^{\mathrm{RW}}(q)$. -/
theorem satisfiesAldousCondition_of_nonneg {V : Type*} [Fintype V] {q : Sym2 V → ℝ}
    (hq : ∀ e : Sym2 V, ¬ e.IsDiag → 0 ≤ q e) : SatisfiesAldousCondition q := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  rw [← satisfiesAldousCondition_comap_equiv e q]
  exact satisfiesAldousCondition_fin fun p hp ↦
    hq (p.map e) (by induction p using Sym2.ind with | _ i j => simpa [e.injective.eq_iff] using hp)

/-- Caputo–Liggett–Richthammer (2010) spectral-gap identity: for all nonnegative symmetric pair
rates on a finite vertex set $V$, $\gamma^{\mathrm{IP}}(q) = \gamma^{\mathrm{RW}}(q)$. -/
theorem ipSpectralGap_eq_rwSpectralGap {V : Type*} [Fintype V] {q : Sym2 V → ℝ}
    (hq : ∀ e : Sym2 V, ¬ e.IsDiag → 0 ≤ q e) : ipSpectralGap q = rwSpectralGap q :=
  satisfiesAldousCondition_of_nonneg hq

/-- Representation-level spectral-gap lower bound: for any orthogonal representation $\rho$ of
$\mathfrak{S}_V$ on a real inner product space $E$ with no nonzero $\mathfrak{S}_V$-invariant
vectors, every $v \in E$ satisfies
\[
  \gamma^{\mathrm{RW}}(q) \, \|v\|^2 \le
  \sum_{\substack{e \in \mathrm{Sym}^2(V) \\ \neg e.\mathrm{IsDiag}}}
    q(e) \, \langle v, (1 - \rho(\tau_e)) v \rangle.
\] -/
theorem rwSpectralGap_mul_norm_sq_le_sum_sym2_rep {V E : Type*} [Fintype V] [DecidableEq V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : Equiv.Perm V →* (E →ₗ[ℝ] E))
    (hρ : ∀ σ x y, ⟪ρ σ x, ρ σ y⟫_ℝ = ⟪x, y⟫_ℝ)
    (hinv : ∀ x : E, (∀ σ : Equiv.Perm V, ρ σ x = x) → x = 0)
    {q : Sym2 V → ℝ} (hq : ∀ e : Sym2 V, ¬ e.IsDiag → 0 ≤ q e) (v : E) :
    rwSpectralGap q * ‖v‖ ^ 2 ≤
      ∑ e ∈ Finset.univ.filter (fun e : Sym2 V ↦ ¬ e.IsDiag),
        q e * ⟪v, (1 - ρ (sym2Swap e)) v⟫_ℝ := by
  let S : Submodule ℝ E := Submodule.span ℝ (Set.range fun σ : Equiv.Perm V ↦ ρ σ v)
  have _ : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  let b := stdOrthonormalBasis ℝ S
  let F : Fin (Module.finrank ℝ S) → EuclideanSpace ℂ (Equiv.Perm V) := fun a ↦
    WithLp.toLp 2 (fun σ ↦ (⟪(b a : E), ρ σ⁻¹ v⟫_ℝ : ℂ))
  have hsum_zero : ∑ σ : Equiv.Perm V, ρ σ⁻¹ v = 0 := by
    refine hinv _ fun τ ↦ ?_; rw [map_sum]
    refine Finset.sum_bij (fun σ _ ↦ σ * τ⁻¹) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ mul_right_cancel h) (fun σ _ ↦ ⟨σ * τ, Finset.mem_univ _, by simp⟩)
      (fun σ _ ↦ by rw [← mul_apply_eq_comp, ← map_mul, mul_inv_rev, inv_inv])
  have hF_orth : ∀ a, inner ℂ (constOne (Equiv.Perm V)) (F a) = 0 := fun a ↦ by
    rw [inner_constOne_eq_sum]
    simp only [F, ← Complex.ofReal_sum, ← inner_sum, hsum_zero, inner_zero_right,
      Complex.ofReal_zero]
  have hmem_orbit : ∀ σ : Equiv.Perm V, ρ σ v ∈ S := fun σ ↦ Submodule.subset_span ⟨σ, rfl⟩
  have hnorm_sum : ∑ a, ‖F a‖ ^ 2 = (Fintype.card (Equiv.Perm V) : ℝ) * ‖v‖ ^ 2 := by
    simp_rw [EuclideanSpace.norm_sq_eq]; rw [Finset.sum_comm]
    have hpt : ∀ σ : Equiv.Perm V, ∑ a, ‖F a σ‖ ^ 2 = ‖v‖ ^ 2 := fun σ ↦ by
      let y : S := ⟨ρ σ⁻¹ v, hmem_orbit σ⁻¹⟩
      have hparseval := b.sum_sq_norm_inner_right y
      have hysq : ‖y‖ ^ 2 = ‖v‖ ^ 2 := by
        change ‖ρ σ⁻¹ v‖ ^ 2 = ‖v‖ ^ 2
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hρ]
      rw [hysq] at hparseval
      simpa only [F, Complex.norm_real, y, Submodule.coe_inner] using hparseval
    simp [hpt]
  have hdir_sum : ∀ e : Sym2 V,
      ∑ a, (inner ℂ (F a) (-permLeftRegLap (sym2Swap e) (F a))).re =
        (Fintype.card (Equiv.Perm V) : ℝ) * ⟪v, (1 - ρ (sym2Swap e)) v⟫_ℝ := fun e ↦ by
    simp_rw [re_inner_neg_permLeftRegLap_eq_half_sum, ← Finset.mul_sum]; rw [Finset.sum_comm]
    have hpt : ∀ σ : Equiv.Perm V,
        ∑ a, ‖F a σ - F a ((sym2Swap e)⁻¹ * σ)‖ ^ 2 = 2 * ⟪v, (1 - ρ (sym2Swap e)) v⟫_ℝ :=
      fun σ ↦ by
      let y : S := ⟨ρ σ⁻¹ v - ρ (σ⁻¹ * sym2Swap e) v, S.sub_mem (hmem_orbit _) (hmem_orbit _)⟩
      have hparseval := b.sum_sq_norm_inner_right y
      have hysq : ‖y‖ ^ 2 = 2 * ⟪v, (1 - ρ (sym2Swap e)) v⟫_ℝ := by
        change ‖ρ σ⁻¹ v - ρ (σ⁻¹ * sym2Swap e) v‖ ^ 2 = _
        have hstep : ρ σ⁻¹ v - ρ (σ⁻¹ * sym2Swap e) v = ρ σ⁻¹ ((1 - ρ (sym2Swap e)) v) := by
          rw [map_mul, mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self, map_sub]
        rw [hstep, ← real_inner_self_eq_norm_sq, hρ, real_inner_self_eq_norm_sq]
        induction e using Sym2.ind with
        | _ x z =>
          rw [sym2Swap_mk, inner_one_sub_swap_eq_half_norm_sq ρ hρ x z v, LinearMap.sub_apply,
            one_apply_eq_self]; ring
      rw [hysq] at hparseval
      refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans hparseval
      simp only [F, ← Complex.ofReal_sub, Complex.norm_real, mul_inv_rev, sym2Swap_inv,
        y, Submodule.coe_inner, inner_sub_right]
    rw [Finset.sum_congr rfl fun σ _ ↦ hpt σ]; simp; ring
  have hcard_pos : (0 : ℝ) < Fintype.card (Equiv.Perm V) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_le : ∑ a, ipSpectralGap q * ‖F a‖ ^ 2 ≤
      ∑ a, (inner ℂ (F a) (-ipGenerator q (F a))).re :=
    Finset.sum_le_sum fun a _ ↦ by
      rw [ipSpectralGap_def]; exact markovSpectralGap_mul_norm_sq_le (ipGenerator q) (hF_orth a)
  rw [← Finset.mul_sum, hnorm_sum, ipSpectralGap_eq_rwSpectralGap hq] at hsum_le
  have hrhs_eq : ∑ a, (inner ℂ (F a) (-ipGenerator q (F a))).re =
      (Fintype.card (Equiv.Perm V) : ℝ) *
        ∑ e ∈ Finset.univ.filter (fun e : Sym2 V ↦ ¬ e.IsDiag),
          q e * ⟪v, (1 - ρ (sym2Swap e)) v⟫_ℝ := by
    simp_rw [re_inner_neg_ipGenerator_eq_sum_sym2]; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hdir_sum]
    rw [Finset.mul_sum, ← Finset.sum_subset
      (Finset.filter_subset (fun e : Sym2 V ↦ ¬ e.IsDiag) _) fun e _ he ↦ by
        have hd : e.IsDiag := by simpa using he
        simp [sym2Swap_of_isDiag hd]]
    exact Finset.sum_congr rfl fun e _ ↦ by ring
  rw [hrhs_eq] at hsum_le; nlinarith

end AldousConjecture

end ProbabilityTheory

namespace SimpleGraph

/-- Every finite simple graph is an Aldous graph ($\gamma^{\mathrm{IP}}(G) =
\gamma^{\mathrm{RW}}(G)$), resolving Aldous's spectral-gap conjecture for all finite graphs. -/
theorem isAldousGraph_all {V : Type*} [Fintype V] (G : SimpleGraph V) : G.IsAldousGraph :=
  ProbabilityTheory.satisfiesAldousCondition_of_nonneg fun e _ ↦ G.edgeRate_nonneg e

/-- Unweighted graph form of Caputo–Liggett–Richthammer: $\gamma^{\mathrm{IP}}(G) =
\gamma^{\mathrm{RW}}(G)$ for every finite simple graph $G$. -/
theorem ipSpectralGap_eq_rwSpectralGap {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.ipSpectralGap = G.rwSpectralGap :=
  G.isAldousGraph_all

end SimpleGraph

end


open Matrix Filter Topology

namespace MFInterchange

namespace G2Aux

open ProbabilityTheory

variable {d n : ℕ}

theorem P_mul_apply (π : Equiv.Perm (Fin n)) (X : Op d n) (x y : Fin n → Fin d) :
    (P d π * X) x y = X (x ∘ π) y := by
  classical
  have key (w : Fin n → Fin d) : x = w ∘ π.symm ↔ w = x ∘ π := by
    constructor
    · rintro rfl; ext; simp
    · rintro rfl; ext; simp
  simp only [Matrix.mul_apply, P, QAlgorithms.Schur.tensorPermutation, Matrix.of_apply, key,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem mul_P_apply (π : Equiv.Perm (Fin n)) (X : Op d n) (x y : Fin n → Fin d) :
    (X * P d π) x y = X x (y ∘ π.symm) := by
  classical
  simp only [Matrix.mul_apply, P, QAlgorithms.Schur.tensorPermutation, Matrix.of_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem swap_conj_apply (u v : Fin n) (X : Op d n) (x y : Fin n → Fin d) :
    (swapOp d u v * X * swapOp d u v) x y = X (x ∘ Equiv.swap u v) (y ∘ Equiv.swap u v) := by
  unfold swapOp
  rw [mul_P_apply, P_mul_apply, Equiv.symm_swap]

theorem LSn_apply (X : Op d n) (x y : Fin n → Fin d) :
    LSn d n X x y = (2 / n : ℂ) * ∑ u : Fin n, ∑ v : Fin n,
      (if u < v then X (x ∘ Equiv.swap u v) (y ∘ Equiv.swap u v) - X x y else 0) := by
  unfold LSn
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, Matrix.smul_apply,
    Matrix.sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  split_ifs
  · rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
      LinearMap.mulLeft_apply, LinearMap.id_apply, Matrix.sub_apply, ← Matrix.mul_assoc,
      swap_conj_apply]
  · rfl

theorem mem_commSn_iff (X : Op d n) :
    X ∈ commSn d n ↔ ∀ (π : Equiv.Perm (Fin n)) (x y : Fin n → Fin d),
      X (x ∘ π) (y ∘ π) = X x y := by
  unfold commSn
  rw [Subalgebra.mem_toSubmodule, Subalgebra.mem_centralizer_iff, Set.forall_mem_range]
  constructor
  · intro h π x y
    have he := congrFun (congrFun (h π) x) (y ∘ π)
    rw [P_mul_apply, mul_P_apply] at he
    simpa [Function.comp_def] using he
  · intro h π
    ext x y
    rw [P_mul_apply, mul_P_apply]
    simpa [Function.comp_def] using h π x (y ∘ π.symm)

/-- Sum a symmetric-square function once per edge, using ordered endpoints. -/
theorem edge_sum {M : Type*} [AddCommMonoid M] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Sym2 (Fin n) → M) :
    (∑ e : Sym2 (Fin n), if e ∈ G.edgeSet then f e else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ G.Adj i j then f s(i,j) else 0 := by
  classical
  let g (p : Fin n × Fin n) := if s(p.1,p.2) ∈ G.edgeSet then f s(p.1,p.2) else 0
  have he : (∑ e : Sym2 (Fin n), if e ∈ G.edgeSet then f e else 0) =
      ∑ p : {p : Fin n × Fin n // p.1 ≤ p.2}, g p.val := by
    apply Fintype.sum_equiv Sym2.sortEquiv
    intro e
    change (if e ∈ G.edgeSet then f e else 0) =
      (if Sym2.sortEquiv.symm (Sym2.sortEquiv e) ∈ G.edgeSet
        then f (Sym2.sortEquiv.symm (Sym2.sortEquiv e)) else 0)
    simp
  rw [he, ← Finset.sum_subtype (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≤ p.2))
    (by simp) g]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [g]
  by_cases ha : G.Adj i j
  · have hij := G.ne_of_adj ha
    simp [ha, lt_iff_le_and_ne, hij]
  · simp [ha]

/-- Pull a matrix entry back along the permutation orbit. -/
noncomputable def lift (x y : Fin n → Fin d) (X : Op d n) :
    EuclideanSpace ℂ (Equiv.Perm (Fin n)) :=
  WithLp.toLp 2 (fun σ : Equiv.Perm (Fin n) ↦ X (x ∘ σ.symm) (y ∘ σ.symm))

theorem lift_apply (x y : Fin n → Fin d) (X : Op d n) (σ : Equiv.Perm (Fin n)) :
    lift x y X σ = X (x ∘ σ.symm) (y ∘ σ.symm) := rfl

theorem lift_LSn (x y : Fin n → Fin d) (X : Op d n) :
    lift x y (LSn d n X) =
      ((2 : ℂ) / n) • (⊤ : SimpleGraph (Fin n)).ipGenerator (lift x y X) := by
  classical
  ext σ
  let F := lift x y X
  let f (e : Sym2 (Fin n)) := F (sym2Swap e * σ) - F σ
  have hr : (⊤ : SimpleGraph (Fin n)).ipGenerator F σ =
      ∑ e : Sym2 (Fin n), if e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet then f e else 0 := by
    simp only [SimpleGraph.ipGenerator_def, ipGenerator_def, LinearMap.sum_apply,
      LinearMap.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      permLeftRegLap_apply, sym2Swap_inv]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet
    · rw [SimpleGraph.edgeRate_of_mem he, if_pos he]
      dsimp only [f]
      push_cast
      ring
    · rw [SimpleGraph.edgeRate_of_notMem he, if_neg he]; simp
  rw [PiLp.smul_apply, hr, edge_sum, lift_apply, LSn_apply, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i < j
  · have hadj : (⊤ : SimpleGraph (Fin n)).Adj i j := (SimpleGraph.top_adj i j).mpr h.ne
    rw [if_pos h, if_pos ⟨h, hadj⟩]
    simp only [f, F, lift_apply, sym2Swap_mk]
    congr 2
  · rw [if_neg h, if_neg (fun h' => h h'.1)]

theorem harmonic_constant {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (A : Module.End ℂ (EuclideanSpace ℂ Ω)) (hA : A (constOne Ω) = 0)
    (hp : 0 < markovSpectralGap A) (f : EuclideanSpace ℂ Ω) (hf : A f = 0) (i j : Ω) :
    f i = f j := by
  classical
  let N : ℂ := Fintype.card Ω
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let c := (∑ σ, f σ) / N
  let g := f - c • constOne Ω
  have ho : inner ℂ (constOne _) g = 0 := by
    rw [inner_constOne_eq_sum]
    simp only [g, PiLp.sub_apply, PiLp.smul_apply, constOne_apply, smul_eq_mul, mul_one,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (∑ σ, f σ) - N * ((∑ σ, f σ) / N) = 0
    field_simp
    ring
  have ha : A g = 0 := by simp [g, hf, hA]
  have he := markovSpectralGap_mul_norm_sq_le A ho
  rw [ha, neg_zero, inner_zero_right, Complex.zero_re] at he
  have hz : g = 0 := norm_eq_zero.mp (by nlinarith [nonpos_of_mul_nonpos_right he hp, norm_nonneg g])
  have hi := congrArg (fun v : EuclideanSpace ℂ Ω ↦ v i) hz
  have hj := congrArg (fun v : EuclideanSpace ℂ Ω ↦ v j) hz
  simp only [g, PiLp.sub_apply, PiLp.smul_apply, constOne_apply, smul_eq_mul, mul_one,
    PiLp.zero_apply, sub_eq_zero] at hi hj
  exact hi.trans hj.symm

theorem eigenvalue_bound {Ω : Type*} [Fintype Ω]
    (A : Module.End ℂ (EuclideanSpace ℂ Ω)) (hA : A (constOne Ω) = 0) (hs : A.IsSymmetric)
    {μ : ℂ} (hμ : μ ≠ 0) (f : EuclideanSpace ℂ Ω) (hf : f ≠ 0) (h : A f = μ • f) :
    markovSpectralGap A ≤ -μ.re := by
  have ho : inner ℂ (constOne _) f = 0 := by
    have he := hs (constOne _) f
    rw [h, inner_smul_right, hA, inner_zero_left] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hμ
  have he := markovSpectralGap_mul_norm_sq_le A ho
  rw [h, ← neg_smul, inner_smul_right, inner_self_eq_norm_sq_to_K] at he
  change markovSpectralGap A * ‖f‖ ^ 2 ≤ (-μ * (↑‖f‖ : ℂ) ^ 2).re at he
  rw [← Complex.ofReal_pow] at he
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.neg_re] at he
  exact le_of_mul_le_mul_right he (sq_pos_of_pos (norm_pos_iff.mpr hf))

/-- The algebraic connectivity of the complete graph on `n ≥ 2` vertices is at least `n`. -/
theorem le_algebraicConnectivity_top (hn : 2 ≤ n) :
    (n : ℝ) ≤ (⊤ : SimpleGraph (Fin n)).algebraicConnectivity := by
  classical
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨u, hu1, hu0, heq⟩ := (SimpleGraph.isLeast_algebraicConnectivity
    (⊤ : SimpleGraph (Fin n))).1
  rw [heq]
  have hterm : ∀ x y : Fin n, (if (⊤ : SimpleGraph (Fin n)).Adj x y then (u x - u y) ^ 2 else 0)
      = u x ^ 2 + u y ^ 2 - 2 * (u x * u y) := by
    intro x y
    by_cases h : x = y
    · subst h; simp; ring
    · rw [if_pos ((SimpleGraph.top_adj x y).mpr h)]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hu0, hu1]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    mul_zero, sub_zero]
  rw [← Finset.mul_sum, hu1]
  linarith

theorem le_ipSpectralGap_top (hn : 2 ≤ n) :
    (n : ℝ) ≤ markovSpectralGap (⊤ : SimpleGraph (Fin n)).ipGenerator := by
  classical
  have h1 : markovSpectralGap (⊤ : SimpleGraph (Fin n)).ipGenerator =
      (⊤ : SimpleGraph (Fin n)).ipSpectralGap := by
    rw [SimpleGraph.ipSpectralGap_def, ipSpectralGap_def, SimpleGraph.ipGenerator_def]
  rw [h1, SimpleGraph.ipSpectralGap_eq_rwSpectralGap,
    SimpleGraph.rwSpectralGap_eq_algebraicConnectivity]
  exact le_algebraicConnectivity_top hn

theorem ipGen_top_constOne :
    (⊤ : SimpleGraph (Fin n)).ipGenerator (constOne _) = 0 := ipGenerator_constOne _

theorem ipGen_top_symm : (⊤ : SimpleGraph (Fin n)).ipGenerator.IsSymmetric :=
  isSymmetric_ipGenerator _

theorem ipGen_lift (hn : 2 ≤ n) (x y : Fin n → Fin d) (X : Op d n) :
    (⊤ : SimpleGraph (Fin n)).ipGenerator (lift x y X) =
      ((n : ℂ) / 2) • lift x y (LSn d n X) := by
  rw [lift_LSn, smul_smul]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show (n : ℂ) / 2 * (2 / n) = 1 by field_simp, one_smul]

theorem ker_LSn (hn : 2 ≤ n) : LinearMap.ker (LSn d n) = commSn d n := by
  classical
  have : Nonempty (Equiv.Perm (Fin n)) := ⟨1⟩
  have hp : (0 : ℝ) < markovSpectralGap (⊤ : SimpleGraph (Fin n)).ipGenerator :=
    lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < n)) (le_ipSpectralGap_top hn)
  ext X
  rw [LinearMap.mem_ker, mem_commSn_iff]
  constructor
  · intro hX π x y
    have hL := ipGen_lift (d := d) hn x y X
    rw [hX] at hL
    have hL' : (⊤ : SimpleGraph (Fin n)).ipGenerator (lift x y X) = 0 := by
      rw [hL]
      ext σ
      simp [lift_apply]
    have hh := harmonic_constant _ ipGen_top_constOne hp (lift x y X) hL' (Equiv.symm π) 1
    rw [lift_apply, lift_apply, Equiv.symm_symm] at hh
    exact hh
  · intro hinv
    ext x y
    rw [LSn_apply]
    simp [hinv]

/-- Every nonzero eigenvalue `μ` of `LSn` has `-Re μ ≥ 2`. -/
theorem two_le_neg_re_of_eig (hn : 2 ≤ n) {μ : ℂ} (hμ : μ ≠ 0) {X : Op d n} (hX : X ≠ 0)
    (hE : LSn d n X = μ • X) : 2 ≤ -μ.re := by
  classical
  obtain ⟨x, y, hxy⟩ : ∃ x y, X x y ≠ 0 := by
    by_contra! h
    exact hX (Matrix.ext fun i j ↦ h i j)
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf : lift x y X ≠ 0 := fun hz ↦ hxy (congrArg
    (fun g : EuclideanSpace ℂ (Equiv.Perm (Fin n)) ↦ g 1) hz)
  have heig : (⊤ : SimpleGraph (Fin n)).ipGenerator (lift x y X) =
      ((n : ℂ) / 2 * μ) • lift x y X := by
    rw [ipGen_lift hn, hE, mul_smul]
    rfl
  have hμ' : (n : ℂ) / 2 * μ ≠ 0 := mul_ne_zero (div_ne_zero hn0 two_ne_zero) hμ
  have hb := eigenvalue_bound _ ipGen_top_constOne ipGen_top_symm hμ' _ hf heig
  have hl := le_ipSpectralGap_top hn
  have hre : ((n : ℂ) / 2 * μ).re = (n : ℝ) / 2 * μ.re := by
    rw [show ((n : ℂ) / 2) = (((n : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
  rw [hre] at hb
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  nlinarith

/-- Halving a sum over ordered pairs of a symmetric function with zero diagonal. -/
theorem two_mul_sum_lt (F : Fin n → Fin n → ℂ) (hs : ∀ u v, F u v = F v u)
    (hd : ∀ u, F u u = 0) :
    2 * ∑ u : Fin n, ∑ v : Fin n, (if u < v then F u v else 0) =
      ∑ u : Fin n, ∑ v : Fin n, F u v := by
  have hpt : ∀ u v, F u v = (if u < v then F u v else 0) + (if v < u then F v u else 0) := by
    intro u v
    rcases lt_trichotomy u v with h | rfl | h
    · simp [h, not_lt_of_gt h]
    · simp [hd]
    · simp [h, not_lt_of_gt h, hs u v]
  conv_rhs => rw [Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hpt u v]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun u v => if v < u then F v u else 0)]
  ring

theorem sum_swap_sub (h : Fin n → ℂ) (i : Fin n) :
    ∑ u : Fin n, ∑ v : Fin n, (h (Equiv.swap u v i) - h i) =
      2 * ((∑ j, h j) - n * h i) := by
  classical
  have hrow : ∀ u, ∑ v : Fin n, (h (Equiv.swap u v i) - h i) =
      (h u - h i) + (if u = i then (∑ j, h j) - n * h i else 0) := by
    intro u
    by_cases hu : u = i
    · subst hu
      simp [Equiv.swap_apply_left, Finset.sum_sub_distrib]
    · rw [if_neg hu, add_zero, Finset.sum_eq_single i]
      · rw [Equiv.swap_apply_right]
      · intro v _ hv
        rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hu) (Ne.symm hv), sub_self]
      · simp
  rw [Finset.sum_congr rfl fun u _ => hrow u, Finset.sum_add_distrib, Finset.sum_ite_eq',
    if_pos (Finset.mem_univ _), Finset.sum_sub_distrib]
  simp
  ring

theorem sum_lt_swap_sub (h : Fin n → ℂ) (i : Fin n) :
    ∑ u : Fin n, ∑ v : Fin n, (if u < v then h (Equiv.swap u v i) - h i else 0) =
      (∑ j, h j) - n * h i := by
  have := two_mul_sum_lt (fun u v => h (Equiv.swap u v i) - h i)
    (fun u v => by rw [Equiv.swap_comm]) (fun u => by simp)
  rw [sum_swap_sub] at this
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  exact mul_left_cancel₀ h2 this

/-- The explicit eigenvector `O = Σ_x (a(x_0) - a(x_1)) |x⟩⟨x|` of eigenvalue `-2`. -/
noncomputable def eigVec (hn : 2 ≤ n) : Op d n :=
  Matrix.of fun x y => if x = y then
    ((if ((x ⟨0, by omega⟩ : Fin d) : ℕ) = 0 then 1 else 0) -
      (if ((x ⟨1, by omega⟩ : Fin d) : ℕ) = 0 then 1 else 0) : ℂ) else 0

theorem eigVec_ne_zero (hd : 2 ≤ d) (hn : 2 ≤ n) : eigVec (d := d) hn ≠ 0 := by
  intro h
  let x : Fin n → Fin d := fun j => if (j : ℕ) = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  have := congrFun (congrFun h x) x
  simp [eigVec, x] at this

theorem LSn_eigVec (hn : 2 ≤ n) : LSn d n (eigVec hn) = (-2 : ℂ) • eigVec hn := by
  classical
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext x y
  rw [LSn_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    set a : Fin d → ℂ := fun k => if (k : ℕ) = 0 then 1 else 0 with ha
    have key : ∀ u v : Fin n, (if u < v then eigVec hn (x ∘ Equiv.swap u v)
        (x ∘ Equiv.swap u v) - eigVec hn x x else 0) =
        (if u < v then (a ∘ x) (Equiv.swap u v ⟨0, by omega⟩) - (a ∘ x) ⟨0, by omega⟩ else 0)
        - (if u < v then (a ∘ x) (Equiv.swap u v ⟨1, by omega⟩) - (a ∘ x) ⟨1, by omega⟩
          else 0) := by
      intro u v
      split_ifs
      · simp [eigVec, a]; ring
      · simp
    simp_rw [key, Finset.sum_sub_distrib, sum_lt_swap_sub]
    simp only [eigVec, Matrix.of_apply, if_true, Function.comp_apply, a]
    field_simp
    ring
  · have hne : ∀ u v : Fin n, x ∘ Equiv.swap u v ≠ y ∘ Equiv.swap u v := by
      intro u v he
      apply hxy
      funext k
      have := congrFun he (Equiv.swap u v k)
      simpa using this
    simp [eigVec, hne, hxy]

theorem gap_LSn (hd : 2 ≤ d) (hn : 2 ≤ n) : DaviesMFHeis.gap (LSn d n) = 2 := by
  apply le_antisymm
  · have hmem : (-2 : ℂ) ∈ DaviesMFHeis.eigsOn (LSn d n) ⊤ \ {0} :=
      ⟨⟨eigVec hn, Submodule.mem_top, eigVec_ne_zero hd hn, LSn_eigVec hn⟩, by norm_num⟩
    have := sInf_le (Set.mem_image_of_mem (fun μ : ℂ => ((-μ.re : ℝ) : EReal)) hmem)
    unfold DaviesMFHeis.gap DaviesMFHeis.gapOn
    refine this.trans (le_of_eq ?_)
    norm_num
    rfl
  · unfold DaviesMFHeis.gap DaviesMFHeis.gapOn
    apply le_sInf
    rintro _ ⟨μ, ⟨⟨X, _, hX, hE⟩, hμ⟩, rfl⟩
    have h2 := EReal.coe_le_coe_iff.mpr (two_le_neg_re_of_eig hn hμ hX hE)
    exact h2

/-! ### Hilbert–Schmidt Poincaré inequality -/

theorem trace_conjTranspose_mul_eq (A B : Op d n) :
    Matrix.trace (Aᴴ * B) = ∑ x, ∑ y, star (A x y) * B x y := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]

theorem sum_comp_perm (σ : Equiv.Perm (Fin n)) (G : (Fin n → Fin d) → ℂ) :
    ∑ x, G (x ∘ σ.symm) = ∑ x, G x :=
  Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl (Fin d))) _ _ (fun _ => rfl)

theorem sum_inner_lift (A B : Op d n) :
    ∑ x, ∑ y, inner ℂ (lift x y A) (lift x y B) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℂ) * Matrix.trace (Aᴴ * B) := by
  rw [trace_conjTranspose_mul_eq]
  set G : (Fin n → Fin d) → (Fin n → Fin d) → ℂ := fun x y => star (A x y) * B x y with hG
  have h0 : ∀ x y, inner ℂ (lift x y A) (lift x y B) =
      ∑ σ : Equiv.Perm (Fin n), G (x ∘ σ.symm) (y ∘ σ.symm) := by
    intro x y
    simp only [PiLp.inner_apply, lift_apply, RCLike.inner_apply, hG]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [mul_comm]
    rfl
  simp_rw [h0]
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
  have h2 : ∀ σ : Equiv.Perm (Fin n), ∑ x : Fin n → Fin d, ∑ y : Fin n → Fin d,
      G (x ∘ σ.symm) (y ∘ σ.symm) = ∑ x, ∑ y, G x y := by
    intro σ
    rw [Finset.sum_congr rfl fun x _ => sum_comp_perm σ (fun y => G (x ∘ σ.symm) y)]
    exact sum_comp_perm σ (fun x => ∑ y, G x y)
  rw [Finset.sum_congr rfl fun σ _ => h2 σ]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hG]

theorem lift_neg (x y : Fin n → Fin d) (X : Op d n) : lift x y (-X) = -lift x y X := by
  ext σ; simp [lift_apply]

theorem hs_poincare (hn : 2 ≤ n) (Z : Op d n)
    (horb : ∀ x y : Fin n → Fin d, ∑ σ : Equiv.Perm (Fin n), Z (x ∘ σ.symm) (y ∘ σ.symm) = 0) :
    2 * (Matrix.trace (Zᴴ * Z)).re ≤ (Matrix.trace (Zᴴ * (-(LSn d n Z)))).re := by
  classical
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hgap := le_ipSpectralGap_top hn
  have hpt : ∀ x y : Fin n → Fin d,
      (n : ℝ) * (inner ℂ (lift x y Z) (lift x y Z)).re ≤
        (n : ℝ) / 2 * (inner ℂ (lift x y Z) (lift x y (-(LSn d n Z)))).re := by
    intro x y
    have ho : inner ℂ (constOne _) (lift x y Z) = 0 := by
      rw [inner_constOne_eq_sum]; exact horb x y
    have h := markovSpectralGap_mul_norm_sq_le (⊤ : SimpleGraph (Fin n)).ipGenerator ho
    rw [ipGen_lift hn, inner_neg_right, inner_smul_right] at h
    rw [lift_neg, inner_neg_right]
    have hre : ((n : ℂ) / 2 * inner ℂ (lift x y Z) (lift x y (LSn d n Z))).re =
        (n : ℝ) / 2 * (inner ℂ (lift x y Z) (lift x y (LSn d n Z))).re := by
      rw [show ((n : ℂ) / 2) = (((n : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.re_ofReal_mul]
    rw [Complex.neg_re, hre] at h
    rw [Complex.neg_re]
    have hnn : (inner ℂ (lift x y Z) (lift x y Z)).re = ‖lift x y Z‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [hnn]
    have := mul_le_mul_of_nonneg_right hgap (sq_nonneg ‖lift x y Z‖)
    linarith
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
    Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hpt x y
  simp only [← Finset.mul_sum] at hsum
  have e1 := congrArg Complex.re (sum_inner_lift Z Z)
  have e2 := congrArg Complex.re (sum_inner_lift Z (-(LSn d n Z)))
  simp only [Complex.re_sum] at e1 e2
  rw [e1, e2] at hsum
  have hN : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by
    exact_mod_cast Fintype.card_pos
  rw [show ((Fintype.card (Equiv.Perm (Fin n)) : ℂ)) =
      ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) : ℂ) by norm_cast,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul] at hsum
  have hpos : (0 : ℝ) < n * Fintype.card (Equiv.Perm (Fin n)) := mul_pos hnpos hN
  nlinarith

/-! ### `H` commutes with the permutation action -/

theorem two_mul_sum_lt' (F : Fin n → Fin n → ℂ) (hs : ∀ u v, F u v = F v u) :
    2 * ∑ u : Fin n, ∑ v : Fin n, (if u < v then F u v else 0) =
      ∑ u : Fin n, ∑ v : Fin n, F u v - ∑ u : Fin n, F u u := by
  classical
  have hpt : ∀ u v, F u v = (if u < v then F u v else 0) + (if v < u then F v u else 0) +
      (if u = v then F u u else 0) := by
    intro u v
    rcases lt_trichotomy u v with h | rfl | h
    · simp [h, not_lt_of_gt h, h.ne]
    · simp
    · simp [h, not_lt_of_gt h, hs u v, h.ne']
  conv_rhs => rw [Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hpt u v]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_comm (f := fun u v => if v < u then F v u else 0)]
  ring

theorem swapOp_apply (u v : Fin n) (a b : Fin n → Fin d) :
    swapOp d u v a b = if a = b ∘ Equiv.swap u v then 1 else 0 := by
  unfold swapOp P QAlgorithms.Schur.tensorPermutation
  rw [Matrix.of_apply]
  exact if_congr (by rw [Equiv.symm_swap]) rfl rfl

theorem swap_conj_iff (σ : Equiv.Perm (Fin n)) (u v : Fin n) (a b : Fin n → Fin d) :
    (a ∘ σ = (b ∘ σ) ∘ Equiv.swap u v) ↔ (a = b ∘ Equiv.swap (σ u) (σ v)) := by
  rw [Equiv.swap_apply_apply]
  constructor
  · intro h; funext k; have := congrFun h (σ⁻¹ k); simpa [Equiv.Perm.mul_apply] using this
  · intro h; funext k; rw [h]; simp

theorem Ham_apply (a b : Fin n → Fin d) :
    Ham d n a b = (-((n : ℂ)⁻¹)) * ∑ u : Fin n, ∑ v : Fin n,
      (if u < v then swapOp d u v a b else 0) := by
  unfold Ham
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> simp

theorem Ham_mem_commSn : Ham d n ∈ commSn d n := by
  rw [mem_commSn_iff]
  intro σ a b
  rw [Ham_apply, Ham_apply]
  congr 1
  apply mul_left_cancel₀ (two_ne_zero (α := ℂ))
  have hs : ∀ (a b : Fin n → Fin d) (u v : Fin n), swapOp d u v a b = swapOp d v u a b := by
    intro a b u v; rw [swapOp_apply, swapOp_apply, Equiv.swap_comm]
  rw [two_mul_sum_lt' _ (hs (a ∘ σ) (b ∘ σ)), two_mul_sum_lt' _ (hs a b)]
  have hc : ∀ u v : Fin n, swapOp d u v (a ∘ σ) (b ∘ σ) = swapOp d (σ u) (σ v) a b := by
    intro u v
    rw [swapOp_apply, swapOp_apply]
    exact if_congr (swap_conj_iff σ u v a b) rfl rfl
  simp only [hc]
  congr 1
  · rw [← Equiv.sum_comp σ (fun u => ∑ v : Fin n, swapOp d u v a b)]
    refine Finset.sum_congr rfl fun u _ => ?_
    exact Equiv.sum_comp σ (fun v => swapOp d (σ u) v a b)
  · exact Equiv.sum_comp σ (fun u => swapOp d u u a b)

theorem Ham_commute (σ : Equiv.Perm (Fin n)) : Commute (Ham d n) (P d σ) := by
  have h := Ham_mem_commSn (d := d) (n := n)
  unfold commSn at h
  rw [Subalgebra.mem_toSubmodule, Subalgebra.mem_centralizer_iff, Set.forall_mem_range] at h
  exact (h σ).symm

/-! ### Gibbs powers -/

/-- The partition function is positive. -/
theorem trace_exp_pos (hd : 1 ≤ d) (β : ℝ) :
    0 < (Matrix.trace (NormedSpace.exp ((-(β : ℂ)) • Ham d n))).re := by
  classical
  have : Nonempty (Fin n → Fin d) := ⟨fun _ => ⟨0, by omega⟩⟩
  set a : ℂ := -(β : ℂ) / 2 with ha
  set E : Op d n := NormedSpace.exp (a • Ham d n) with hE
  have hsplit : NormedSpace.exp ((-(β : ℂ)) • Ham d n) = E * E := by
    rw [hE, ← Matrix.exp_add_of_commute _ _ ((Commute.refl _).smul_left _ |>.smul_right _),
      ← add_smul]
    congr 2
    rw [ha]; ring
  have hherm : Eᴴ = E := by
    rw [hE, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, (Ham_isHermitian d n).eq]
    congr 2
    rw [ha]; simp [Complex.conj_ofReal]
  have hne : E ≠ 0 := (Matrix.isUnit_exp _).ne_zero
  rw [hsplit, ← hherm]
  open scoped ComplexOrder in
  have hnn : 0 ≤ Matrix.trace (Eᴴ * E) := (Matrix.posSemidef_conjTranspose_mul_self E).trace_nonneg
  have hnz : Matrix.trace (Eᴴ * E) ≠ 0 := by
    rw [Ne, Matrix.trace_conjTranspose_mul_self_eq_zero_iff]; exact hne
  open scoped ComplexOrder in
  have hpos : 0 < Matrix.trace (Eᴴ * E) := lt_of_le_of_ne hnn (Ne.symm hnz)
  rw [hherm] at hpos ⊢
  open scoped ComplexOrder in
  exact (Complex.pos_iff.mp hpos).1

theorem gibbsPow_mul (hd : 1 ≤ d) (β s t : ℝ) :
    SysBathGibbs.gibbsPow β (Ham d n) s * SysBathGibbs.gibbsPow β (Ham d n) t =
      SysBathGibbs.gibbsPow β (Ham d n) (s + t) := by
  have hZ := trace_exp_pos (n := n) hd β
  unfold SysBathGibbs.gibbsPow
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← Matrix.exp_add_of_commute _ _ ((Commute.refl _).smul_left _ |>.smul_right _),
    ← add_smul, ← Complex.ofReal_mul, ← Real.rpow_add hZ]
  congr 3
  · ring
  · push_cast; ring

theorem gibbsPow_zero (β : ℝ) : SysBathGibbs.gibbsPow β (Ham d n) 0 = 1 := by
  unfold SysBathGibbs.gibbsPow
  simp

theorem gibbsPow_herm (β s : ℝ) :
    (SysBathGibbs.gibbsPow β (Ham d n) s)ᴴ = SysBathGibbs.gibbsPow β (Ham d n) s := by
  unfold SysBathGibbs.gibbsPow
  rw [Matrix.conjTranspose_smul, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul,
    (Ham_isHermitian d n).eq]
  simp [Complex.conj_ofReal]

theorem gibbsPow_commute (hd : 2 ≤ d) (hn : 2 ≤ n) (β s : ℝ) (σ : Equiv.Perm (Fin n)) :
    Commute (SysBathGibbs.gibbsPow β (Ham d n) s) (P d σ) := by
  have h : Commute (Ham d n) (P d σ) := Ham_commute σ
  unfold SysBathGibbs.gibbsPow
  exact ((h.smul_left _).exp_left).smul_left _

theorem gibbsPow_mem_commSn (hd : 2 ≤ d) (hn : 2 ≤ n) (β s : ℝ) :
    SysBathGibbs.gibbsPow β (Ham d n) s ∈ commSn d n := by
  unfold commSn
  rw [Subalgebra.mem_toSubmodule, Subalgebra.mem_centralizer_iff, Set.forall_mem_range]
  intro σ
  exact (gibbsPow_commute hd hn β s σ).symm.eq

theorem kmsInner_eq (hd : 1 ≤ d) (β : ℝ) (A B : Op d n) :
    SysBathGibbs.kmsInner β (Ham d n) A B =
      Matrix.trace ((SysBathGibbs.gibbsPow β (Ham d n) (1 / 4) * A *
          SysBathGibbs.gibbsPow β (Ham d n) (1 / 4))ᴴ *
        (SysBathGibbs.gibbsPow β (Ham d n) (1 / 4) * B *
          SysBathGibbs.gibbsPow β (Ham d n) (1 / 4))) := by
  set R := SysBathGibbs.gibbsPow β (Ham d n) (1 / 4) with hR
  have hRR : R * R = SysBathGibbs.gibbsPow β (Ham d n) (1 / 2) := by
    rw [hR, gibbsPow_mul hd]; norm_num
  have hRh : Rᴴ = R := gibbsPow_herm β _
  unfold SysBathGibbs.kmsInner
  rw [← hRR]
  calc Matrix.trace (R * R * Aᴴ * (R * R) * B)
      = Matrix.trace (R * (R * Aᴴ * R * R * B)) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((R * Aᴴ * R * R * B) * R) := Matrix.trace_mul_comm _ _
    _ = _ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hRh]
      simp only [Matrix.mul_assoc]

theorem LSn_sandwich (A B X : Op d n)
    (hA : ∀ u v : Fin n, A * swapOp d u v = swapOp d u v * A)
    (hB : ∀ u v : Fin n, swapOp d u v * B = B * swapOp d u v) :
    A * LSn d n X * B = LSn d n (A * X * B) := by
  have hL : ∀ Y : Op d n, LSn d n Y = ((2 : ℂ) / n) • ∑ u : Fin n, ∑ v : Fin n,
      (if u < v then swapOp d u v * Y * swapOp d u v - Y else 0) := by
    intro Y
    unfold LSn
    simp only [LinearMap.smul_apply, LinearMap.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs
    · simp [Matrix.mul_assoc]
    · rfl
  rw [hL, hL, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs
  · rw [show A * (swapOp d u v * X * swapOp d u v - X) * B =
        (A * swapOp d u v) * X * (swapOp d u v * B) - A * X * B by noncomm_ring, hA, hB]
    noncomm_ring
  · simp

/-- The orbit-indicator matrix of the pair `(x, y)`. -/
noncomputable def orbitInd (x y : Fin n → Fin d) : Op d n :=
  Matrix.of fun a b => ∑ σ : Equiv.Perm (Fin n), if a ∘ σ = x ∧ b ∘ σ = y then (1 : ℂ) else 0

theorem orbitInd_mem (x y : Fin n → Fin d) : orbitInd x y ∈ commSn d n := by
  rw [mem_commSn_iff]
  intro π a b
  simp only [orbitInd, Matrix.of_apply]
  exact Equiv.sum_comp (Equiv.mulLeft π)
    (fun τ : Equiv.Perm (Fin n) => if a ∘ τ = x ∧ b ∘ τ = y then (1 : ℂ) else 0)

theorem trace_orbitInd (x y : Fin n → Fin d) (Z : Op d n) :
    Matrix.trace ((orbitInd x y)ᴴ * Z) =
      ∑ σ : Equiv.Perm (Fin n), Z (x ∘ σ.symm) (y ∘ σ.symm) := by
  classical
  have hiff : ∀ (σ : Equiv.Perm (Fin n)) (a b : Fin n → Fin d), a ∘ σ = b ↔ a = b ∘ σ.symm := by
    intro σ a b; constructor
    · rintro rfl; ext k; simp
    · rintro rfl; ext k; simp
  have hs : ∀ (c : Prop) [Decidable c], star (if c then (1 : ℂ) else 0) = if c then 1 else 0 := by
    intro c _; split_ifs <;> simp
  rw [trace_conjTranspose_mul_eq]
  simp only [orbitInd, Matrix.of_apply, star_sum, hs, Finset.sum_mul, hiff]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp [ite_and]

theorem kms_poincare (hd : 2 ≤ d) (hn : 2 ≤ n) (β : ℝ) (O : Op d n) (hO : O ∈ SnPerp d n β) :
    2 * kmsN β O ^ 2 ≤ (kms β O (-(LSn d n O))).re := by
  have hd1 : 1 ≤ d := by omega
  set R := SysBathGibbs.gibbsPow β (Ham d n) (1 / 4) with hR
  set S := SysBathGibbs.gibbsPow β (Ham d n) (-1 / 4) with hS
  have hRS : R * S = 1 := by
    rw [hR, hS, gibbsPow_mul hd1, show (1 / 4 : ℝ) + -1 / 4 = 0 by norm_num, gibbsPow_zero]
  have hSR : S * R = 1 := by
    rw [hR, hS, gibbsPow_mul hd1, show (-1 / 4 : ℝ) + 1 / 4 = 0 by norm_num, gibbsPow_zero]
  set Z := R * O * R with hZ
  have horb : ∀ x y : Fin n → Fin d,
      ∑ σ : Equiv.Perm (Fin n), Z (x ∘ σ.symm) (y ∘ σ.symm) = 0 := by
    intro x y
    rw [← trace_orbitInd]
    have hmem : S * orbitInd x y * S ∈ commSn d n := by
      have h1 := gibbsPow_mem_commSn hd hn β (-1 / 4)
      have h2 := orbitInd_mem (d := d) x y
      unfold commSn at h1 h2 ⊢
      rw [Subalgebra.mem_toSubmodule] at h1 h2 ⊢
      exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ h1 h2) h1
    have h0 : SysBathGibbs.kmsInner β (Ham d n) (S * orbitInd x y * S) O = 0 := hO _ hmem
    rw [kmsInner_eq hd1] at h0
    have hW : R * (S * orbitInd x y * S) * R = orbitInd x y := by
      rw [show R * (S * orbitInd x y * S) * R = (R * S) * orbitInd x y * (S * R) by
        simp only [Matrix.mul_assoc], hRS, hSR, Matrix.one_mul, Matrix.mul_one]
    rw [hW] at h0
    exact h0
  have hP := hs_poincare hn Z horb
  have hnn : 0 ≤ (Matrix.trace (Zᴴ * Z)).re := by
    open scoped ComplexOrder in
    have h := (Matrix.posSemidef_conjTranspose_mul_self Z).trace_nonneg
    open scoped ComplexOrder in
    exact (Complex.nonneg_iff.mp h).1
  have hkN : kmsN β O ^ 2 = (Matrix.trace (Zᴴ * Z)).re := by
    unfold kmsN SysBathGibbs.kmsNorm SysBathGibbs.hsNorm
    rw [Real.sq_sqrt hnn]
  have hRc : ∀ u v : Fin n, R * swapOp d u v = swapOp d u v * R := fun u v =>
    (gibbsPow_commute hd hn β (1 / 4) (Equiv.swap u v)).eq
  have hRc' : ∀ u v : Fin n, swapOp d u v * R = R * swapOp d u v := fun u v => (hRc u v).symm
  have hk : kms β O (-(LSn d n O)) = Matrix.trace (Zᴴ * (-(LSn d n Z))) := by
    unfold kms
    rw [kmsInner_eq hd1, Matrix.mul_neg, Matrix.neg_mul, LSn_sandwich R R O hRc hRc']
  rw [hkN, hk]
  exact hP

end G2Aux

open G2Aux in
theorem lemma_G_2_proof (d n : ℕ) (hd : 2 ≤ d) (hn : 2 ≤ n) (β : ℝ) (hβ : 0 < β) :
    LinearMap.ker (LSn d n) = commSn d n ∧
    DaviesMFHeis.gap (LSn d n) = 2 ∧
    ∀ O ∈ SnPerp d n β, 2 * kmsN β O ^ 2 ≤ (kms β O (-(LSn d n O))).re :=
  ⟨ker_LSn hn, gap_LSn hd hn, fun O hO => kms_poincare hd hn β O hO⟩

end MFInterchange

open Matrix Filter Topology MFInterchange MFInterchange.G2Aux

theorem solution (d n : ℕ) (hd : 2 ≤ d) (hn : 2 ≤ n) (β : ℝ) (hβ : 0 < β) :
    LinearMap.ker (LSn d n) = commSn d n ∧
    DaviesMFHeis.gap (LSn d n) = 2 ∧
    ∀ O ∈ SnPerp d n β, 2 * kmsN β O ^ 2 ≤ (kms β O (-(LSn d n O))).re :=
  lemma_G_2_proof d n hd hn β hβ

