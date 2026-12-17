-- Prove2me | solution 1 for ShendeQSD.Synthesis.demultiplex
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-17T17:40:53.930116+00:00
-- url     : https://prove2.me/submissions/a150870f-e620-40cf-a69b-574ac4df09b0

import Definitions.hex_50.hex_86.Def_ShendeQSD_Synthesis_mux2
import Definitions.hex_a0.hex_3a.Def_ShendeQSD_Synthesis_muxRot
import Definitions.hex_d5.hex_1b.Def_ShendeQSD_Synthesis_rz

open scoped Kronecker Matrix
open ShendeQSD.Synthesis

namespace SolDemultiplex

private lemma one_kronecker_eq_mux2 {ι : Type*} (V : Matrix ι ι ℂ) :
    ((1 : Matrix Bool Bool ℂ) ⊗ₖ V) = mux2 V V := by
  ext ⟨a, i⟩ ⟨b, j⟩
  cases a <;> cases b <;> simp [mux2, Matrix.kroneckerMap]

private lemma mux2_mul {ι : Type*} [Fintype ι] (A₀ A₁ B₀ B₁ : Matrix ι ι ℂ) :
    mux2 A₀ A₁ * mux2 B₀ B₁ = mux2 (A₀ * B₀) (A₁ * B₁) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  cases a <;> cases b <;>
    simp [mux2, Matrix.mul_apply, Fintype.sum_prod_type]

private lemma muxRot_rz_eq_mux2 {ι : Type*} [DecidableEq ι] (θ : ι → ℝ) :
    muxRot rz θ =
      mux2 (Matrix.diagonal fun i => Complex.exp (-((θ i : ℂ) / 2) * Complex.I))
           (Matrix.diagonal fun i => Complex.exp (((θ i : ℂ) / 2) * Complex.I)) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  cases a <;> cases b <;>
    by_cases h : i = j <;> simp [muxRot, rz, mux2, Matrix.diagonal, h]

private lemma diagonal_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℂ) (hd : ∀ i, ‖d i‖ = 1) :
    Matrix.diagonal d ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  by_cases h : i = j
  · subst h
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply]
    have hnorm : Complex.normSq (d i) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hd i, one_pow]
    have := Complex.mul_conj (d i)
    rw [hnorm, Complex.ofReal_one] at this
    simpa [mul_comm] using this
  · simp [Matrix.diagonal_apply_ne, Matrix.one_apply_ne, h]

/-- Every linear isometry on a finite-dimensional complex inner product space admits an
orthonormal eigenbasis. -/
private lemma exists_orthonormalBasis_eigenvectors :
    ∀ (n : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E],
      Module.finrank ℂ E = n →
      ∀ T : E →ₗ[ℂ] E, (∀ x y, inner ℂ (T x) (T y) = inner ℂ x y) →
      ∃ (b : OrthonormalBasis (Fin n) ℂ E) (μ : Fin n → ℂ),
        (∀ i, ‖μ i‖ = 1) ∧ (∀ i, T (b i) = μ i • b i)
  | 0, E, _, _, _, hdim, T, _ => by
      have : Subsingleton E := Module.finrank_zero_iff.mp hdim
      refine ⟨(stdOrthonormalBasis ℂ E).reindex (finCongr hdim), Fin.elim0,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | n + 1, E, _, _, _, hdim, T, hT => by
      have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℂ E)
      obtain ⟨μ₀, hμ₀⟩ := Module.End.exists_eigenvalue T
      obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := hμ₀.exists_hasEigenvector
      have hv₀_eq : T v₀ = μ₀ • v₀ := (Module.End.mem_eigenspace_iff.mp hv₀_mem)
      have hv₀_norm_pos : (0 : ℝ) < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
      let v : E := ((‖v₀‖⁻¹ : ℝ) : ℂ) • v₀
      have hv_norm : ‖v‖ = 1 := by
        simp [v, norm_smul, inv_mul_cancel₀ hv₀_norm_pos.ne']
      have hv_eig : T v = μ₀ • v := by
        dsimp only [v]
        rw [map_smul, hv₀_eq, smul_comm]
      have hμ₀_norm : ‖μ₀‖ = 1 := by
        have h1 : ‖T v‖ = ‖v‖ := by
          have := hT v v
          rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
          have hsq : ‖T v‖ ^ 2 = ‖v‖ ^ 2 := by exact_mod_cast this
          nlinarith [norm_nonneg (T v), norm_nonneg v]
        rw [hv_eig, norm_smul, hv_norm, mul_one] at h1
        exact h1
      have hμ₀_ne : μ₀ ≠ 0 := by
        intro h; rw [h, norm_zero] at hμ₀_norm; norm_num at hμ₀_norm
      let L : Submodule ℂ E := ℂ ∙ v
      let K : Submodule ℂ E := Lᗮ
      have hK_inv : ∀ w ∈ K, T w ∈ K := by
        intro w hw
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hw ⊢
        have hw' : inner ℂ v w = 0 := inner_eq_zero_symm.mp hw
        have h2 : inner ℂ (T v) (T w) = inner ℂ v w := hT v w
        rw [hv_eig, inner_smul_left, hw'] at h2
        have hstar_ne : starRingEnd ℂ μ₀ ≠ 0 := by
          intro h
          have h0 : μ₀ = 0 := by
            have := congrArg (starRingEnd ℂ) h
            simpa using this
          exact hμ₀_ne h0
        have hvw : inner ℂ v (T w) = 0 := (mul_eq_zero.mp h2).resolve_left hstar_ne
        exact inner_eq_zero_symm.mp hvw
      have hdimL : Module.finrank ℂ L = 1 := by
        apply finrank_span_singleton
        intro h; rw [h, norm_zero] at hv_norm; norm_num at hv_norm
      have hdimK : Module.finrank ℂ K = n := by
        have hadd := Submodule.finrank_add_finrank_orthogonal L
        dsimp only [K]
        omega
      let TK : K →ₗ[ℂ] K :=
        { toFun := fun w => ⟨T w.1, hK_inv w.1 w.2⟩
          map_add' := fun x y => Subtype.ext (map_add T x.1 y.1)
          map_smul' := fun c x => Subtype.ext (map_smul T c x.1) }
      have hTK : ∀ x y : K, inner ℂ (TK x) (TK y) = inner ℂ x y := fun x y => hT x.1 y.1
      obtain ⟨b', μ', hμ'_norm, hb'_eig⟩ :=
        exists_orthonormalBasis_eigenvectors n K hdimK TK hTK
      let vec : Fin (n + 1) → E := Fin.cons v (fun i => (b' i : E))
      have horth : Orthonormal ℂ vec := by
        rw [orthonormal_iff_ite]
        intro i j
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · simp [vec, inner_self_eq_norm_sq_to_K, hv_norm]
        · simp only [vec, Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero j').symm, ↓reduceIte]
          have hmem : (b' j' : E) ∈ K := (b' j').2
          rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hmem
          rw [inner_eq_zero_symm] at hmem
          exact hmem
        · simp only [vec, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero, ↓reduceIte]
          have hmem : (b' i' : E) ∈ K := (b' i').2
          rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hmem
          exact hmem
        · simp only [vec, Fin.cons_succ, Fin.succ_inj]
          change inner ℂ (b' i') (b' j') = _
          rw [orthonormal_iff_ite.mp b'.orthonormal i' j']
      have hcard : Fintype.card (Fin (n + 1)) = Module.finrank ℂ E := by simp [hdim]
      let b0 := basisOfOrthonormalOfCardEqFinrank horth hcard
      have hb0_coe : (b0 : Fin (n + 1) → E) = vec := by
        ext i; simp [b0, basisOfOrthonormalOfCardEqFinrank]
      let b : OrthonormalBasis (Fin (n + 1)) ℂ E :=
        b0.toOrthonormalBasis (by rw [hb0_coe]; exact horth)
      refine ⟨b, Fin.cons μ₀ μ', ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun i' => ?_) i
        · simpa using hμ₀_norm
        · simpa using hμ'_norm i'
      · intro i
        have hbi : b i = vec i := by
          rw [← hb0_coe]
          simp [b]
        rw [hbi]
        refine Fin.cases ?_ (fun i' => ?_) i
        · simpa [vec] using hv_eig
        · exact congrArg Subtype.val (hb'_eig i')

/-- Every unitary matrix on a finite index type is unitarily diagonalizable with unit-modulus
eigenvalues. -/
private lemma unitary_diagonalize {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (hM : M ∈ Matrix.unitaryGroup ι ℂ) :
    ∃ (V : Matrix ι ι ℂ) (_ : V ∈ Matrix.unitaryGroup ι ℂ) (lam : ι → ℂ),
      (∀ i, ‖lam i‖ = 1) ∧ M = V * Matrix.diagonal lam * star V := by
  let T : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι := Matrix.toEuclideanLin M
  have hT : ∀ x y, inner ℂ (T x) (T y) = inner ℂ x y := by
    intro x y
    have hM' : Mᴴ * M = 1 := (Matrix.mem_unitaryGroup_iff'.mp hM)
    simp only [T, Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct]
    rw [dotProduct_comm, dotProduct_comm y.ofLp]
    calc
      dotProduct (star (M *ᵥ x.ofLp)) (M *ᵥ y.ofLp)
          = dotProduct (star x.ofLp ᵥ* Mᴴ) (M *ᵥ y.ofLp) := by
            rw [Matrix.star_mulVec]
      _ = dotProduct (star x.ofLp) ((Mᴴ * M) *ᵥ y.ofLp) := by
            rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      _ = dotProduct (star x.ofLp) y.ofLp := by rw [hM', Matrix.one_mulVec]
  have hdim : Module.finrank ℂ (EuclideanSpace ℂ ι) = Fintype.card ι := by
    simp [finrank_euclideanSpace]
  obtain ⟨b₀, μ₀, hμ₀, hb₀⟩ :=
    exists_orthonormalBasis_eigenvectors (Fintype.card ι) (EuclideanSpace ℂ ι) hdim T hT
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι) := b₀.reindex e
  let lam : ι → ℂ := fun i => μ₀ (e.symm i)
  let V : Matrix ι ι ℂ := (EuclideanSpace.basisFun ι ℂ).toBasis.toMatrix b.toBasis
  have hV : V ∈ Matrix.unitaryGroup ι ℂ :=
    (EuclideanSpace.basisFun ι ℂ).toMatrix_orthonormalBasis_mem_unitary b
  have hMV : M * V = V * Matrix.diagonal lam := by
    ext r j
    have hcol : ∀ j, M *ᵥ (b j).ofLp = (lam j • b j).ofLp := by
      intro j
      have := hb₀ (e.symm j)
      simpa [T, b, lam, OrthonormalBasis.reindex_apply] using congrArg WithLp.ofLp this
    have hVj : ∀ r j, V r j = (b j).ofLp r := fun _ _ => rfl
    calc
      (M * V) r j = ∑ k, M r k * (b j).ofLp k := by
        simp [Matrix.mul_apply, hVj]
      _ = (M *ᵥ (b j).ofLp) r := rfl
      _ = (lam j • b j).ofLp r := by rw [hcol j]
      _ = lam j * (b j).ofLp r := rfl
      _ = V r j * lam j := by rw [hVj, mul_comm]
      _ = (V * Matrix.diagonal lam) r j := by simp [Matrix.mul_diagonal]
  refine ⟨V, hV, lam, fun i => hμ₀ (e.symm i), ?_⟩
  have hVV : V * star V = 1 := Matrix.mem_unitaryGroup_iff.mp hV
  calc
    M = M * (V * star V) := by rw [hVV, mul_one]
    _ = (M * V) * star V := by rw [Matrix.mul_assoc]
    _ = V * Matrix.diagonal lam * star V := by rw [hMV]

end SolDemultiplex

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (∀ U₀ ∈ Matrix.unitaryGroup ι ℂ, ∀ U₁ ∈ Matrix.unitaryGroup ι ℂ,
      ∃ V ∈ Matrix.unitaryGroup ι ℂ, ∃ W ∈ Matrix.unitaryGroup ι ℂ, ∃ θ : ι → ℝ,
        mux2 U₀ U₁ =
          ((1 : Matrix Bool Bool ℂ) ⊗ₖ V) * muxRot rz θ * ((1 : Matrix Bool Bool ℂ) ⊗ₖ W)) ∧
    (∀ V ∈ Matrix.unitaryGroup ι ℂ, ∀ W ∈ Matrix.unitaryGroup ι ℂ, ∀ θ : ι → ℝ,
      ∃ U₀ ∈ Matrix.unitaryGroup ι ℂ, ∃ U₁ ∈ Matrix.unitaryGroup ι ℂ,
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ V) * muxRot rz θ * ((1 : Matrix Bool Bool ℂ) ⊗ₖ W) =
          mux2 U₀ U₁) ∧
    (∀ U₀ ∈ Matrix.unitaryGroup ι ℂ, ∀ U₁ ∈ Matrix.unitaryGroup ι ℂ,
      ∃ V ∈ Matrix.unitaryGroup ι ℂ, ∃ W ∈ Matrix.unitaryGroup ι ℂ, ∃ d : ι → ℂ,
        (∀ i, ‖d i‖ = 1) ∧
        mux2 U₀ U₁ = ((1 : Matrix Bool Bool ℂ) ⊗ₖ V) *
          mux2 (Matrix.diagonal d) (Matrix.diagonal (star d)) *
          ((1 : Matrix Bool Bool ℂ) ⊗ₖ W)) := by
  have hpart3 :
      ∀ U₀ ∈ Matrix.unitaryGroup ι ℂ, ∀ U₁ ∈ Matrix.unitaryGroup ι ℂ,
        ∃ V ∈ Matrix.unitaryGroup ι ℂ, ∃ W ∈ Matrix.unitaryGroup ι ℂ, ∃ d : ι → ℂ,
          (∀ i, ‖d i‖ = 1) ∧
          mux2 U₀ U₁ = ((1 : Matrix Bool Bool ℂ) ⊗ₖ V) *
            mux2 (Matrix.diagonal d) (Matrix.diagonal (star d)) *
            ((1 : Matrix Bool Bool ℂ) ⊗ₖ W) := by
    intro U₀ hU₀ U₁ hU₁
    have hM : U₀ * star U₁ ∈ Matrix.unitaryGroup ι ℂ :=
      mul_mem hU₀ (Unitary.star_mem hU₁)
    obtain ⟨V, hV, lam, hlam, hdiag⟩ := SolDemultiplex.unitary_diagonalize (U₀ * star U₁) hM
    let d : ι → ℂ := fun i => Complex.exp (((Complex.arg (lam i) / 2 : ℝ) : ℂ) * Complex.I)
    have hd_norm : ∀ i, ‖d i‖ = 1 := fun i => Complex.norm_exp_ofReal_mul_I _
    have hd_sq : ∀ i, d i * d i = lam i := by
      intro i
      simp only [d, ← Complex.exp_add]
      have harg : (((Complex.arg (lam i) / 2 : ℝ) : ℂ) * Complex.I +
          ((Complex.arg (lam i) / 2 : ℝ) : ℂ) * Complex.I) =
          (Complex.arg (lam i) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg]
      have hpolar := Complex.norm_mul_exp_arg_mul_I (lam i)
      rw [hlam i, Complex.ofReal_one, one_mul] at hpolar
      exact hpolar
    have hd_star_mul : ∀ i, d i * star (d i) = 1 := by
      intro i
      have hnorm : Complex.normSq (d i) = 1 := by
        rw [Complex.normSq_eq_norm_sq, hd_norm i, one_pow]
      have := Complex.mul_conj (d i)
      rw [hnorm, Complex.ofReal_one] at this
      exact this
    let W : Matrix ι ι ℂ := Matrix.diagonal (star d) * star V * U₀
    have hDstar : Matrix.diagonal (star d) ∈ Matrix.unitaryGroup ι ℂ :=
      SolDemultiplex.diagonal_mem_unitaryGroup (star d) (fun i => by simp [hd_norm i])
    have hW : W ∈ Matrix.unitaryGroup ι ℂ :=
      mul_mem (mul_mem hDstar (Unitary.star_mem hV)) hU₀
    have hVstarV : V * star V = 1 := Matrix.mem_unitaryGroup_iff.mp hV
    have hU₀starU₀ : star U₀ * U₀ = 1 := Matrix.mem_unitaryGroup_iff'.mp hU₀
    have hblock0 : V * Matrix.diagonal d * W = U₀ := by
      dsimp only [W]
      have hdd : Matrix.diagonal d * Matrix.diagonal (star d) = 1 := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j
        by_cases h : i = j
        · subst h; simpa [Complex.star_def] using hd_star_mul i
        · simp [Matrix.diagonal_apply_ne, Matrix.one_apply_ne, h]
      calc
        V * Matrix.diagonal d * (Matrix.diagonal (star d) * star V * U₀)
            = V * (Matrix.diagonal d * Matrix.diagonal (star d)) * star V * U₀ := by
              simp only [Matrix.mul_assoc]
        _ = (V * star V) * U₀ := by rw [hdd, mul_one]
        _ = U₀ := by rw [hVstarV, one_mul]
    have hblock1 : V * Matrix.diagonal (star d) * W = U₁ := by
      dsimp only [W]
      have hdd : Matrix.diagonal (star d) * Matrix.diagonal (star d) =
          Matrix.diagonal (star lam) := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1; ext i
        change star (d i) * star (d i) = star (lam i)
        rw [← star_mul, hd_sq i]
      have hstar_diag : V * Matrix.diagonal (star lam) * star V = U₁ * star U₀ := by
        have hst := congrArg star hdiag
        simp only [star_mul, Matrix.star_eq_conjTranspose,
          Matrix.diagonal_conjTranspose] at hst
        simpa [Matrix.mul_assoc, Matrix.star_eq_conjTranspose] using hst.symm
      calc
        V * Matrix.diagonal (star d) * (Matrix.diagonal (star d) * star V * U₀)
            = (V * (Matrix.diagonal (star d) * Matrix.diagonal (star d)) * star V) * U₀ := by
              simp only [Matrix.mul_assoc]
        _ = (V * Matrix.diagonal (star lam) * star V) * U₀ := by rw [hdd]
        _ = (U₁ * star U₀) * U₀ := by rw [hstar_diag]
        _ = U₁ * (star U₀ * U₀) := by rw [Matrix.mul_assoc]
        _ = U₁ := by rw [hU₀starU₀, mul_one]
    refine ⟨V, hV, W, hW, d, hd_norm, ?_⟩
    rw [SolDemultiplex.one_kronecker_eq_mux2, SolDemultiplex.one_kronecker_eq_mux2,
      SolDemultiplex.mux2_mul, SolDemultiplex.mux2_mul, hblock0, hblock1]
  refine ⟨?_, ?_, hpart3⟩
  · intro U₀ hU₀ U₁ hU₁
    obtain ⟨V, hV, W, hW, d, hd_norm, heq⟩ := hpart3 U₀ hU₀ U₁ hU₁
    let θ : ι → ℝ := fun i => -2 * Complex.arg (d i)
    have hrz : muxRot rz θ = mux2 (Matrix.diagonal d) (Matrix.diagonal (star d)) := by
      rw [SolDemultiplex.muxRot_rz_eq_mux2]
      have h0 : (fun i => Complex.exp (-((θ i : ℂ) / 2) * Complex.I)) = d := by
        ext i
        have harg : -((θ i : ℂ) / 2) * Complex.I = (Complex.arg (d i) : ℂ) * Complex.I := by
          simp only [θ]; push_cast; ring
        rw [harg]
        have hpolar := Complex.norm_mul_exp_arg_mul_I (d i)
        rw [hd_norm i, Complex.ofReal_one, one_mul] at hpolar
        exact hpolar
      have h1 : (fun i => Complex.exp (((θ i : ℂ) / 2) * Complex.I)) = star d := by
        ext i
        have h0i : Complex.exp (-((θ i : ℂ) / 2) * Complex.I) = d i := congrFun h0 i
        rw [Pi.star_apply, ← h0i, Complex.star_def, ← Complex.exp_conj]
        congr 1
        simp [Complex.conj_I, map_ofNat]
      rw [h0, h1]
    exact ⟨V, hV, W, hW, θ, by rw [hrz]; exact heq⟩
  · intro V hV W hW θ
    let d₀ : ι → ℂ := fun i => Complex.exp (-((θ i : ℂ) / 2) * Complex.I)
    let d₁ : ι → ℂ := fun i => Complex.exp (((θ i : ℂ) / 2) * Complex.I)
    have hd₀ : Matrix.diagonal d₀ ∈ Matrix.unitaryGroup ι ℂ :=
      SolDemultiplex.diagonal_mem_unitaryGroup d₀ (fun i => by
        dsimp only [d₀]
        have : -((θ i : ℂ) / 2) * Complex.I = ((-(θ i / 2) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I])
    have hd₁ : Matrix.diagonal d₁ ∈ Matrix.unitaryGroup ι ℂ :=
      SolDemultiplex.diagonal_mem_unitaryGroup d₁ (fun i => by
        dsimp only [d₁]
        have : ((θ i : ℂ) / 2) * Complex.I = (((θ i / 2) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I])
    refine ⟨V * Matrix.diagonal d₀ * W, mul_mem (mul_mem hV hd₀) hW,
      V * Matrix.diagonal d₁ * W, mul_mem (mul_mem hV hd₁) hW, ?_⟩
    rw [SolDemultiplex.one_kronecker_eq_mux2, SolDemultiplex.one_kronecker_eq_mux2,
      SolDemultiplex.muxRot_rz_eq_mux2, SolDemultiplex.mux2_mul, SolDemultiplex.mux2_mul]
