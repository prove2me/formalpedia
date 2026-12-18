-- Prove2me | solution 1 for ShadowIncapacity.eq_S12
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:29:17.144118+00:00
-- url     : https://prove2.me/submissions/2b9b08a9-2278-47d4-b984-605ed38ff9ba

import Mathlib
import Definitions.hex_01.hex_53.Def_ShadowIncapacity_Orders

set_option autoImplicit false

open ShadowIncapacity
open Matrix
open scoped ComplexOrder Kronecker BigOperators

namespace S12W

/-! ## Part A: linear expansions, reindexing, relative entropy invariance -/

section A

variable {A B : Type}

/-- The linear map underlying a complex-linear `Φ`. -/
def linOf (Φ : SOp A B) (h : IsCLinear Φ) : Op A →ₗ[ℂ] Op B where
  toFun := Φ
  map_add' := h.1
  map_smul' := h.2

lemma expand [Fintype A] [DecidableEq A] {Φ : SOp A B} (h : IsCLinear Φ) (X : Op A) :
    Φ X = ∑ a, ∑ a', X a a' • Φ (Matrix.single a a' 1) := by
  have hX : X = ∑ a, ∑ a', X a a' • (Matrix.single a a' (1 : ℂ)) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single X]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun a' _ => ?_))
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  have : Φ X = linOf Φ h (∑ a, ∑ a', X a a' • (Matrix.single a a' (1 : ℂ))) := by
    rw [← hX]; rfl
  rw [this, map_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [map_sum]
  refine Finset.sum_congr rfl (fun a' _ => ?_)
  rw [map_smul]
  rfl

lemma expand_apply [Fintype A] [DecidableEq A] {Φ : SOp A B} (h : IsCLinear Φ) (X : Op A)
    (b b' : B) : Φ X b b' = ∑ a, ∑ a', X a a' * Φ (Matrix.single a a' 1) b b' := by
  rw [expand h X]
  simp [Matrix.sum_apply]

lemma lin_sub {Φ : SOp A B} (h : IsCLinear Φ) (X Y : Op A) : Φ (X - Y) = Φ X - Φ Y :=
  map_sub (linOf Φ h) X Y

lemma lin_smul {Φ : SOp A B} (h : IsCLinear Φ) (c : ℂ) (X : Op A) : Φ (c • X) = c • Φ X :=
  h.2 c X

variable {R R' : Type}

lemma ampR_apply [Fintype A] [DecidableEq A] {Φ : SOp A B} (h : IsCLinear Φ)
    (X : Op (R × A)) (x y : R × B) :
    ampR Φ X x y = ∑ a, ∑ a', X (x.1, a) (y.1, a') * Φ (Matrix.single a a' 1) x.2 y.2 := by
  unfold ampR
  rw [Matrix.of_apply, expand_apply h]
  rfl

lemma ampR_sub_smul {Φ : SOp A B} (h : IsCLinear Φ) (c : ℂ) (X Y : Op (R × A)) :
    ampR Φ (c • X - Y) = c • ampR Φ X - ampR Φ Y := by
  ext x y
  have : (Matrix.of fun a a' => (c • X - Y) (x.1, a) (y.1, a')) =
      c • (Matrix.of fun a a' => X (x.1, a) (y.1, a')) - Matrix.of fun a a' => Y (x.1, a) (y.1, a') := by
    ext a a'; simp
  show Φ (Matrix.of fun a a' => (c • X - Y) (x.1, a) (y.1, a')) x.2 y.2 = _
  rw [this, lin_sub h, lin_smul h]
  rfl

/-- `ampR` commutes with reindexing the reference system. -/
lemma ampR_submatrix (Φ : SOp A B) (e : R' → R) (X : Op (R × A)) :
    ampR Φ (X.submatrix (Prod.map e id) (Prod.map e id)) =
      (ampR Φ X).submatrix (Prod.map e id) (Prod.map e id) := by
  ext x y
  rfl

lemma ampR_trace [Fintype A] [Fintype B] [Fintype R] {Φ : SOp A B} (hTP : IsTP Φ)
    (X : Op (R × A)) : (ampR Φ X).trace = X.trace := by
  unfold Matrix.trace
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have := hTP (Matrix.of fun a a' => X (x, a) (x, a'))
  unfold Matrix.trace at this
  simpa [ampR] using this

/-- Complete positivity with an arbitrary finite reference system. -/
lemma cp_gen [Fintype A] [Fintype B] {Φ : SOp A B} (hCP : IsCP Φ) (R : Type) [Fintype R]
    (X : Op (R × A)) (hX : X.PosSemidef) : (ampR Φ X).PosSemidef := by
  classical
  let e := Fintype.equivFin R
  have h1 := hCP (Fintype.card R) (X.submatrix (Prod.map e.symm id) (Prod.map e.symm id))
    (hX.submatrix _)
  rw [ampR_submatrix] at h1
  have h2 := h1.submatrix (Prod.map e id)
  rw [Matrix.submatrix_submatrix] at h2
  have he : (Prod.map e.symm id ∘ Prod.map e id : R × B → R × B) = id := by
    funext p
    rcases p with ⟨r, b⟩
    simp only [Function.comp_apply, Prod.map_apply, Equiv.symm_apply_apply, id_eq]
  rw [he, Matrix.submatrix_id_id] at h2
  exact h2

/-! ### Reindexing by an equivalence -/

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

lemma trace_sub_equiv (e : n ≃ m) (X : Op m) : (X.submatrix e e).trace = X.trace := by
  unfold Matrix.trace
  exact Equiv.sum_comp e (fun i => X i i)

lemma mulVec_sub_equiv (e : n ≃ m) (X : Op m) (w : m → ℂ) :
    (X.submatrix e e) *ᵥ (w ∘ e) = (X *ᵥ w) ∘ e := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Function.comp_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun j => X (e i) j * w j)

lemma suppLE_sub (e : n ≃ m) {ρ σ : Op m} (h : SuppLE ρ σ) :
    SuppLE (ρ.submatrix e e) (σ.submatrix e e) := by
  intro y hy
  obtain ⟨v, rfl⟩ := hy
  have hv : (ρ.submatrix e e) *ᵥ v = (ρ *ᵥ (v ∘ e.symm)) ∘ e := by
    rw [← mulVec_sub_equiv]
    congr 1
    funext i; simp
  obtain ⟨w, hw⟩ := h ⟨v ∘ e.symm, rfl⟩
  refine ⟨w ∘ e, ?_⟩
  change (σ.submatrix e e) *ᵥ (w ∘ e) = (ρ.submatrix e e) *ᵥ v
  rw [mulVec_sub_equiv, hv]
  change (σ.mulVecLin w) ∘ e = _
  rw [hw]
  rfl

lemma sub_sub_symm (e : n ≃ m) (X : Op m) : (X.submatrix e e).submatrix e.symm e.symm = X := by
  rw [Matrix.submatrix_submatrix]
  have : (e ∘ e.symm : m → m) = id := by funext i; simp
  rw [this, Matrix.submatrix_id_id]

lemma suppLE_sub_iff (e : n ≃ m) (ρ σ : Op m) :
    SuppLE (ρ.submatrix e e) (σ.submatrix e e) ↔ SuppLE ρ σ := by
  refine ⟨fun h => ?_, suppLE_sub e⟩
  have := suppLE_sub e.symm h
  rwa [sub_sub_symm, sub_sub_symm] at this

/-- The star-algebra homomorphism `X ↦ X.submatrix e e`. -/
def subStar (e : n ≃ m) : Matrix m m ℂ →⋆ₐ[ℂ] Matrix n n ℂ :=
  { (Matrix.reindexAlgEquiv ℂ ℂ e.symm).toAlgHom with
    map_star' := fun X => by
      simp [Matrix.coe_reindexAlgEquiv, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_submatrix] }

lemma subStar_apply (e : n ≃ m) (X : Op m) : subStar e X = X.submatrix e e := rfl

lemma hermFun_eq_cfc (f : ℝ → ℝ) (X : Op m) (hX : X.IsHermitian) : hermFun f X = cfc f X := by
  rw [hX.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  unfold hermFun
  rw [dif_pos hX]
  rfl

lemma hermFun_sub (f : ℝ → ℝ) (e : n ≃ m) (X : Op m) (hX : X.IsHermitian) :
    hermFun f (X.submatrix e e) = (hermFun f X).submatrix e e := by
  have hX' : (X.submatrix e e).IsHermitian := hX.submatrix e
  rw [hermFun_eq_cfc f _ hX', hermFun_eq_cfc f _ hX, ← subStar_apply, ← subStar_apply]
  refine ((subStar e).map_cfc f X ?_ ?_ ?_ ?_).symm
  · rw [continuousOn_iff_continuous_domRestrict]; fun_prop
  · have : (⇑(subStar e) : Op m → Op n) = fun Y => Y.submatrix e e := by
      funext Y; exact subStar_apply e Y
    rw [this]
    exact continuous_id.matrix_submatrix e e
  · exact hX
  · rw [subStar_apply]; exact hX'

lemma relEnt_sub (e : n ≃ m) (ρ σ : Op m) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    relEnt (ρ.submatrix e e) (σ.submatrix e e) = relEnt ρ σ := by
  unfold relEnt
  rw [hermFun_sub _ e ρ hρ, hermFun_sub _ e σ hσ]
  have h1 : (ρ.submatrix e e * ((hermFun Real.log ρ).submatrix e e -
      (hermFun Real.log σ).submatrix e e)).trace =
      (ρ * (hermFun Real.log ρ - hermFun Real.log σ)).trace := by
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, trace_sub_equiv, trace_sub_equiv]
  rw [h1]
  by_cases h : SuppLE ρ σ
  · rw [if_pos h, if_pos ((suppLE_sub_iff e ρ σ).mpr h)]
  · rw [if_neg h, if_neg (fun h' => h ((suppLE_sub_iff e ρ σ).mp h'))]

lemma isDensity_sub (e : n ≃ m) {ρ : Op m} (h : IsDensity ρ) : IsDensity (ρ.submatrix e e) :=
  ⟨h.1.submatrix e, by rw [trace_sub_equiv]; exact h.2⟩

end A


/-! ## Part B: support preservation under completely positive maps -/

section B

open scoped MatrixOrder

variable {n : Type} [Fintype n] [DecidableEq n]

lemma toLp_inj {v w : n → ℂ} (h : WithLp.toLp 2 v = WithLp.toLp 2 w) : v = w := by
  have := congrArg WithLp.ofLp h
  simpa using this

/-- `ker M ≤ ker N` implies `range Nᴴ ≤ range Mᴴ`. -/
lemma range_le_of_ker_le (M N : Matrix n n ℂ) (h : LinearMap.ker M.mulVecLin ≤ LinearMap.ker N.mulVecLin) :
    LinearMap.range Nᴴ.mulVecLin ≤ LinearMap.range Mᴴ.mulVecLin := by
  have hk : LinearMap.ker (Matrix.toEuclideanLin M) ≤ LinearMap.ker (Matrix.toEuclideanLin N) := by
    intro v hv
    rw [LinearMap.mem_ker, Matrix.toEuclideanLin_apply] at hv ⊢
    have hv' : M *ᵥ WithLp.ofLp v = 0 := by
      have := congrArg WithLp.ofLp hv
      simpa using this
    have : N *ᵥ WithLp.ofLp v = 0 := h hv'
    rw [this]
    rfl
  have h2 := Submodule.orthogonal_le hk
  rw [LinearMap.orthogonal_ker, LinearMap.orthogonal_ker,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint] at h2
  rintro y ⟨v, rfl⟩
  have hy : WithLp.toLp 2 (Nᴴ *ᵥ v) ∈ LinearMap.range (Matrix.toEuclideanLin Nᴴ) :=
    ⟨WithLp.toLp 2 v, by rw [Matrix.toEuclideanLin_apply_piLp_toLp]⟩
  obtain ⟨w, hw⟩ := h2 hy
  refine ⟨WithLp.ofLp w, ?_⟩
  rw [Matrix.toEuclideanLin_apply] at hw
  exact toLp_inj hw

lemma herm_range_le {P Q : Matrix n n ℂ} (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (h : LinearMap.ker Q.mulVecLin ≤ LinearMap.ker P.mulVecLin) :
    LinearMap.range P.mulVecLin ≤ LinearMap.range Q.mulVecLin := by
  have := range_le_of_ker_le Q P h
  rwa [hP.eq, hQ.eq] at this

/-- The easy direction: for Hermitian `P`, `Q`, `range P ≤ range Q` gives `ker Q ≤ ker P`. -/
lemma ker_le_of_range_le {P Q : Matrix n n ℂ} (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (h : LinearMap.range P.mulVecLin ≤ LinearMap.range Q.mulVecLin) :
    LinearMap.ker Q.mulVecLin ≤ LinearMap.ker P.mulVecLin := by
  intro v hv
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
  obtain ⟨w, hw⟩ := h ⟨P *ᵥ v, rfl⟩
  simp only [Matrix.mulVecLin_apply] at hw
  -- ⟨P v, P v⟩ = ⟨v, P P v⟩ = ⟨v, Q w⟩ = ⟨Q v, w⟩ = 0
  have h1 : star (P *ᵥ v) ⬝ᵥ (P *ᵥ v) = 0 := by
    have e1 : star (P *ᵥ v) ⬝ᵥ (P *ᵥ v) = star v ⬝ᵥ (P *ᵥ (P *ᵥ v)) := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hP.eq]
    rw [e1, ← hw]
    have e2 : star v ⬝ᵥ (Q *ᵥ w) = star (Q *ᵥ v) ⬝ᵥ w := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hQ.eq]
    rw [e2, hv, star_zero, zero_dotProduct]
  exact dotProduct_star_self_eq_zero.mp h1

lemma ker_of_dom {P Q : Matrix n n ℂ} (hP : P.PosSemidef) (c : ℝ)
    (hd : ((c : ℂ) • Q - P).PosSemidef) :
    LinearMap.ker Q.mulVecLin ≤ LinearMap.ker P.mulVecLin := by
  intro v hv
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
  have h1 := hd.dotProduct_mulVec_nonneg v
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hv, smul_zero, zero_sub,
    dotProduct_neg] at h1
  have h2 := hP.dotProduct_mulVec_nonneg v
  have h3 : star v ⬝ᵥ (P *ᵥ v) = 0 := le_antisymm (neg_nonneg.mp h1) h2
  exact (hP.dotProduct_mulVec_zero_iff v).mp h3

/-- Domination `P ≤ c Q` of positive semidefinite matrices gives `supp P ⊆ supp Q`. -/
lemma suppLE_of_dom {P Q : Matrix n n ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) (c : ℝ)
    (hd : ((c : ℂ) • Q - P).PosSemidef) : SuppLE P Q :=
  herm_range_le hP.1 hQ.1 (ker_of_dom hP c hd)

/-- A positive semidefinite `Z` is dominated by a multiple of the identity. -/
lemma psd_le_smul_one {Z : Matrix n n ℂ} (hZ : Z.PosSemidef) :
    ∃ c : ℝ, 0 ≤ c ∧ ((c : ℂ) • (1 : Matrix n n ℂ) - Z).PosSemidef := by
  set ev := hZ.1.eigenvalues
  set U : Matrix n n ℂ := (hZ.1.eigenvectorUnitary : Matrix n n ℂ)
  refine ⟨∑ i, ev i, Finset.sum_nonneg (fun i _ => hZ.eigenvalues_nonneg i), ?_⟩
  have hspec := hZ.1.spectral_theorem
  have hUU : U * star U = 1 := Unitary.mul_star_self_of_mem hZ.1.eigenvectorUnitary.2
  have heq : ((∑ i, ev i : ℝ) : ℂ) • (1 : Matrix n n ℂ) - Z =
      U * Matrix.diagonal (fun i => (((∑ j, ev j) - ev i : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rw [hspec]
    rw [Unitary.conjStarAlgAut_apply, ← Matrix.star_eq_conjTranspose]
    have : Matrix.diagonal (fun i => (((∑ j, ev j) - ev i : ℝ) : ℂ)) =
        ((∑ i, ev i : ℝ) : ℂ) • (1 : Matrix n n ℂ) - Matrix.diagonal (RCLike.ofReal ∘ ev) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Matrix.diagonal_apply_eq]
      · simp [Matrix.diagonal_apply_ne _ hij, hij]
    rw [this, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU]
  rw [heq]
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  have : ev i ≤ ∑ j, ev j :=
    Finset.single_le_sum (fun j _ => hZ.eigenvalues_nonneg j) (Finset.mem_univ i)
  exact Complex.zero_le_real.mpr (by linarith)

/-- Column-wise choice: `range B ≤ range C` gives `B = C * W`. -/
lemma exists_factor {B C : Matrix n n ℂ}
    (h : LinearMap.range B.mulVecLin ≤ LinearMap.range C.mulVecLin) : ∃ W : Matrix n n ℂ, C * W = B := by
  have hc : ∀ j, ∃ z : n → ℂ, C *ᵥ z = B *ᵥ Pi.single j 1 := by
    intro j
    obtain ⟨z, hz⟩ := h ⟨Pi.single j 1, rfl⟩
    exact ⟨z, hz⟩
  choose z hz using hc
  refine ⟨Matrix.of fun i j => z j i, ?_⟩
  ext i j
  have := congrFun (hz j) i
  simp only [Matrix.mulVec, dotProduct] at this
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply]
  rw [this]
  simp [Pi.single_apply]

/-- `supp ρ ⊆ supp σ` for positive semidefinite `ρ`, `σ` gives `ρ ≤ c σ`. -/
lemma dom_of_suppLE {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (h : SuppLE ρ σ) :
    ∃ c : ℝ, 0 ≤ c ∧ ((c : ℂ) • σ - ρ).PosSemidef := by
  have hk : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := ker_le_of_range_le hρ.1 hσ.1 h
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hσ.nonneg
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  rw [Matrix.star_eq_conjTranspose] at hC hB
  have hkCB : LinearMap.ker C.mulVecLin ≤ LinearMap.ker B.mulVecLin := by
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    have h1 : σ *ᵥ v = 0 := by rw [hC, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
    have h2 : ρ *ᵥ v = 0 := hk h1
    have h3 : star (B *ᵥ v) ⬝ᵥ (B *ᵥ v) = 0 := by
      have : star (B *ᵥ v) ⬝ᵥ (B *ᵥ v) = star v ⬝ᵥ (ρ *ᵥ v) := by
        rw [hB, ← Matrix.mulVec_mulVec, Matrix.star_mulVec, Matrix.dotProduct_mulVec (star v) Bᴴ]
      rw [this, h2, dotProduct_zero]
    exact dotProduct_star_self_eq_zero.mp h3
  obtain ⟨W, hW⟩ := exists_factor (range_le_of_ker_le C B hkCB)
  obtain ⟨c, hc0, hcZ⟩ := psd_le_smul_one (Matrix.posSemidef_self_mul_conjTranspose W)
  refine ⟨c, hc0, ?_⟩
  have hBW : B = Wᴴ * C := by
    have := congrArg Matrix.conjTranspose hW
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_conjTranspose] at this
    exact this.symm
  have : (c : ℂ) • σ - ρ = Cᴴ * ((c : ℂ) • (1 : Matrix n n ℂ) - W * Wᴴ) * C := by
    rw [hC, hB, hBW, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [this]
  exact hcZ.conjTranspose_mul_mul_same C

end B

/-! ## Part C: support preservation by `ampR`, general references, factorization of `tensorMap` -/

section C

variable {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E]

lemma suppLE_ampR {R : Type} [Fintype R] [DecidableEq R] {Φ : SOp A B} (hL : IsCLinear Φ)
    (hCP : IsCP Φ) {ρ σ : Op (R × A)} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (h : SuppLE ρ σ) :
    SuppLE (ampR Φ ρ) (ampR Φ σ) := by
  obtain ⟨c, _, hd⟩ := dom_of_suppLE hρ hσ h
  have h1 := cp_gen hCP R _ hd
  rw [ampR_sub_smul hL] at h1
  exact suppLE_of_dom (cp_gen hCP R ρ hρ) (cp_gen hCP R σ hσ) c h1

lemma isDensity_ampR {R : Type} [Fintype R] {Φ : SOp A B} (hΦ : IsChannel Φ) {ρ : Op (R × A)}
    (h : IsDensity ρ) : IsDensity (ampR Φ ρ) :=
  ⟨cp_gen hΦ.2.1 R ρ h.1, by rw [ampR_trace hΦ.2.2]; exact h.2⟩

lemma ampR_submatrix_equiv {R R' : Type} (Φ : SOp A B) (e : R' ≃ R) (X : Op (R × A)) :
    ampR Φ (X.submatrix (e.prodCongr (Equiv.refl A)) (e.prodCongr (Equiv.refl A))) =
      (ampR Φ X).submatrix (e.prodCongr (Equiv.refl B)) (e.prodCongr (Equiv.refl B)) := by
  ext x y
  rfl

/-- The complete less-noisy inequality for an arbitrary finite reference system. -/
lemma cre_gen {M : SOp A E} {N : SOp A B} (h : CRE M N) (hM : IsCP M) (hN : IsCP N)
    (R : Type) [Fintype R] [DecidableEq R] (ρ σ : Op (R × A)) (hρ : IsDensity ρ)
    (hσ : IsDensity σ) (hs : SuppLE ρ σ) :
    relEnt (ampR N ρ) (ampR N σ) ≤ relEnt (ampR M ρ) (ampR M σ) := by
  let e : Fin (Fintype.card R) ≃ R := (Fintype.equivFin R).symm
  have h1 := h (Fintype.card R) (ρ.submatrix (e.prodCongr (Equiv.refl A)) (e.prodCongr (Equiv.refl A)))
    (σ.submatrix (e.prodCongr (Equiv.refl A)) (e.prodCongr (Equiv.refl A)))
    (isDensity_sub _ hρ) (isDensity_sub _ hσ) ((suppLE_sub_iff _ ρ σ).mpr hs)
  rw [ampR_submatrix_equiv, ampR_submatrix_equiv, ampR_submatrix_equiv, ampR_submatrix_equiv,
    relEnt_sub _ _ _ (cp_gen hN R ρ hρ.1).1 (cp_gen hN R σ hσ.1).1,
    relEnt_sub _ _ _ (cp_gen hM R ρ hρ.1).1 (cp_gen hM R σ hσ.1).1] at h1
  exact h1

/-- `((x, y), z) ↦ ((x, z), y)`. -/
def sw (X Y Z : Type) : (X × Y) × Z ≃ (X × Z) × Y where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun p := ((p.1.1, p.2), p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- `(x, (y, z)) ↦ ((x, z), y)`. -/
def e3 (X Y Z : Type) : X × (Y × Z) ≃ (X × Z) × Y where
  toFun p := ((p.1, p.2.2), p.2.1)
  invFun q := (q.1.1, (q.2, q.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- `((x, z), y) ↦ (x, (y, z))`. -/
def f1 (X Y Z : Type) : (X × Z) × Y ≃ X × (Y × Z) where
  toFun p := (p.1.1, (p.2, p.1.2))
  invFun q := ((q.1, q.2.2), q.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

variable {A₁ A₂ C₁ C₂ : Type} [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂]
  [Fintype C₁] [DecidableEq C₁] [Fintype C₂] [DecidableEq C₂]

/-- `Φ₁ ⊗ Φ₂ = (Φ₁ on the first factor) ∘ (Φ₂ on the second factor)`. -/
lemma factor1 {R : Type} {Φ₁ : SOp A₁ C₁} {Φ₂ : SOp A₂ C₂} (h₁ : IsCLinear Φ₁) (h₂ : IsCLinear Φ₂)
    (X : Op (R × (A₁ × A₂))) :
    ampR (tensorMap Φ₁ Φ₂) X =
      (ampR Φ₁ ((ampR Φ₂ (X.submatrix (Equiv.prodAssoc R A₁ A₂) (Equiv.prodAssoc R A₁ A₂))).submatrix
        (sw R C₂ A₁) (sw R C₂ A₁))).submatrix (e3 R C₁ C₂) (e3 R C₁ C₂) := by
  ext ⟨x, c₁, c₂⟩ ⟨y, c₁', c₂'⟩
  rw [Matrix.submatrix_apply, ampR_apply h₁]
  simp only [Matrix.submatrix_apply, ampR_apply h₂]
  simp only [ampR, tensorMap, Matrix.of_apply, e3, sw, Equiv.coe_fn_mk, Equiv.prodAssoc_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a₁ _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a₁' _ => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun a₂ _ => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun a₂' _ => ?_)
  ring

/-- `Φ₁ ⊗ Φ₂ = (Φ₂ on the second factor) ∘ (Φ₁ on the first factor)`. -/
lemma factor2 {R : Type} {Φ₁ : SOp A₁ C₁} {Φ₂ : SOp A₂ C₂} (h₁ : IsCLinear Φ₁) (h₂ : IsCLinear Φ₂)
    (X : Op (R × (A₁ × A₂))) :
    ampR (tensorMap Φ₁ Φ₂) X =
      (ampR Φ₂ ((ampR Φ₁ (X.submatrix (f1 R A₁ A₂) (f1 R A₁ A₂))).submatrix
        (sw R C₁ A₂) (sw R C₁ A₂))).submatrix (Equiv.prodAssoc R C₁ C₂).symm
          (Equiv.prodAssoc R C₁ C₂).symm := by
  ext ⟨x, c₁, c₂⟩ ⟨y, c₁', c₂'⟩
  rw [Matrix.submatrix_apply, ampR_apply h₂]
  simp only [Matrix.submatrix_apply, ampR_apply h₁]
  simp only [ampR, tensorMap, Matrix.of_apply, f1, sw, Equiv.coe_fn_mk, Equiv.prodAssoc_symm_apply,
    Fintype.sum_prod_type]
  have key : ∀ (f : A₁ → A₂ → A₁ → A₂ → ℂ),
      ∑ a₁, ∑ a₂, ∑ a₁', ∑ a₂', f a₁ a₂ a₁' a₂' = ∑ a₂, ∑ a₂', ∑ a₁, ∑ a₁', f a₁ a₂ a₁' a₂' := by
    intro f
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a₂ _ => ?_)
    have : ∀ a₁, ∑ a₁', ∑ a₂', f a₁ a₂ a₁' a₂' = ∑ a₂', ∑ a₁', f a₁ a₂ a₁' a₂' :=
      fun a₁ => Finset.sum_comm
    simp_rw [this]
    exact Finset.sum_comm
  refine (key _).trans ?_
  refine Finset.sum_congr rfl (fun a₂ _ => ?_)
  refine Finset.sum_congr rfl (fun a₂' _ => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun a₁ _ => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun a₁' _ => ?_)
  ring

end C

/-! ## Part D: Eq. (S12), two pairs -/

theorem part1 {A₁ A₂ B₁ B₂ E₁ E₂ : Type} [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂]
    [Fintype B₁] [DecidableEq B₁] [Fintype B₂] [DecidableEq B₂] [Fintype E₁] [DecidableEq E₁]
    [Fintype E₂] [DecidableEq E₂]
    (M₁ : SOp A₁ E₁) (N₁ : SOp A₁ B₁) (M₂ : SOp A₂ E₂) (N₂ : SOp A₂ B₂)
    (hM₁ : IsChannel M₁) (hN₁ : IsChannel N₁) (hM₂ : IsChannel M₂) (hN₂ : IsChannel N₂)
    (h₁ : CRE M₁ N₁) (h₂ : CRE M₂ N₂) : CRE (tensorMap M₁ M₂) (tensorMap N₁ N₂) := by
  intro r ρ σ hρ hσ hs
  -- Step 1: replace `N₁` by `M₁`, with reference `Fin r × B₂`
  have s1 : relEnt (ampR (tensorMap N₁ N₂) ρ) (ampR (tensorMap N₁ N₂) σ) ≤
      relEnt (ampR (tensorMap M₁ N₂) ρ) (ampR (tensorMap M₁ N₂) σ) := by
    rw [factor1 hN₁.1 hN₂.1 ρ, factor1 hN₁.1 hN₂.1 σ, factor1 hM₁.1 hN₂.1 ρ,
      factor1 hM₁.1 hN₂.1 σ]
    have hρ₁ := isDensity_sub (sw (Fin r) B₂ A₁)
      (isDensity_ampR hN₂ (isDensity_sub (Equiv.prodAssoc (Fin r) A₁ A₂) hρ))
    have hσ₁ := isDensity_sub (sw (Fin r) B₂ A₁)
      (isDensity_ampR hN₂ (isDensity_sub (Equiv.prodAssoc (Fin r) A₁ A₂) hσ))
    have hs₁ := suppLE_sub (sw (Fin r) B₂ A₁)
      (suppLE_ampR hN₂.1 hN₂.2.1 (hρ.1.submatrix (Equiv.prodAssoc (Fin r) A₁ A₂))
        (hσ.1.submatrix (Equiv.prodAssoc (Fin r) A₁ A₂))
        (suppLE_sub (Equiv.prodAssoc (Fin r) A₁ A₂) hs))
    rw [relEnt_sub _ _ _ (cp_gen hN₁.2.1 _ _ hρ₁.1).1 (cp_gen hN₁.2.1 _ _ hσ₁.1).1,
      relEnt_sub _ _ _ (cp_gen hM₁.2.1 _ _ hρ₁.1).1 (cp_gen hM₁.2.1 _ _ hσ₁.1).1]
    exact cre_gen h₁ hM₁.2.1 hN₁.2.1 _ _ _ hρ₁ hσ₁ hs₁
  -- Step 2: replace `N₂` by `M₂`, with reference `Fin r × E₁`
  have s2 : relEnt (ampR (tensorMap M₁ N₂) ρ) (ampR (tensorMap M₁ N₂) σ) ≤
      relEnt (ampR (tensorMap M₁ M₂) ρ) (ampR (tensorMap M₁ M₂) σ) := by
    rw [factor2 hM₁.1 hN₂.1 ρ, factor2 hM₁.1 hN₂.1 σ, factor2 hM₁.1 hM₂.1 ρ,
      factor2 hM₁.1 hM₂.1 σ]
    have hρ₂ := isDensity_sub (sw (Fin r) E₁ A₂)
      (isDensity_ampR hM₁ (isDensity_sub (f1 (Fin r) A₁ A₂) hρ))
    have hσ₂ := isDensity_sub (sw (Fin r) E₁ A₂)
      (isDensity_ampR hM₁ (isDensity_sub (f1 (Fin r) A₁ A₂) hσ))
    have hs₂ := suppLE_sub (sw (Fin r) E₁ A₂)
      (suppLE_ampR hM₁.1 hM₁.2.1 (hρ.1.submatrix (f1 (Fin r) A₁ A₂))
        (hσ.1.submatrix (f1 (Fin r) A₁ A₂)) (suppLE_sub (f1 (Fin r) A₁ A₂) hs))
    rw [relEnt_sub _ _ _ (cp_gen hN₂.2.1 _ _ hρ₂.1).1 (cp_gen hN₂.2.1 _ _ hσ₂.1).1,
      relEnt_sub _ _ _ (cp_gen hM₂.2.1 _ _ hρ₂.1).1 (cp_gen hM₂.2.1 _ _ hσ₂.1).1]
    exact cre_gen h₂ hM₂.2.1 hN₂.2.1 _ _ _ hρ₂ hσ₂ hs₂
  exact s1.trans s2

/-! ## Part E: reindexed channels, tensor products of channels, tensor powers -/

section E

variable {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E]
variable {A' B' E' : Type} [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
  [Fintype E'] [DecidableEq E']

/-- A map conjugated by reindexings of its input and output. -/
def conj (eA : A' ≃ A) (eB : B' ≃ B) (Φ : SOp A B) : SOp A' B' :=
  fun X => (Φ (X.submatrix eA.symm eA.symm)).submatrix eB eB

lemma ampR_conj {R : Type} (eA : A' ≃ A) (eB : B' ≃ B) (Φ : SOp A B) (X : Op (R × A')) :
    ampR (conj eA eB Φ) X =
      (ampR Φ (X.submatrix ((Equiv.refl R).prodCongr eA.symm) ((Equiv.refl R).prodCongr eA.symm))).submatrix
        ((Equiv.refl R).prodCongr eB) ((Equiv.refl R).prodCongr eB) := by
  ext x y
  rfl

lemma conj_channel {Φ : SOp A B} (h : IsChannel Φ) (eA : A' ≃ A) (eB : B' ≃ B) :
    IsChannel (conj eA eB Φ) := by
  refine ⟨⟨fun X Y => ?_, fun c X => ?_⟩, fun r X hX => ?_, fun X => ?_⟩
  · have : (X + Y).submatrix eA.symm eA.symm =
        X.submatrix eA.symm eA.symm + Y.submatrix eA.symm eA.symm := by ext; simp
    simp only [conj, this, h.1.1]
    ext; simp
  · have : (c • X).submatrix eA.symm eA.symm = c • X.submatrix eA.symm eA.symm := by ext; simp
    simp only [conj, this, h.1.2]
    ext; simp
  · rw [ampR_conj]
    exact (cp_gen h.2.1 _ _ (hX.submatrix _)).submatrix _
  · simp only [conj]
    rw [trace_sub_equiv, h.2.2, trace_sub_equiv]

lemma conj_cre {M : SOp A E} {N : SOp A B} (h : CRE M N) (hM : IsCP M) (hN : IsCP N)
    (eA : A' ≃ A) (eE : E' ≃ E) (eB : B' ≃ B) : CRE (conj eA eE M) (conj eA eB N) := by
  intro r ρ σ hρ hσ hs
  rw [ampR_conj, ampR_conj, ampR_conj, ampR_conj]
  have hρ' := isDensity_sub ((Equiv.refl (Fin r)).prodCongr eA.symm) hρ
  have hσ' := isDensity_sub ((Equiv.refl (Fin r)).prodCongr eA.symm) hσ
  have hs' := suppLE_sub ((Equiv.refl (Fin r)).prodCongr eA.symm) hs
  rw [relEnt_sub _ _ _ (cp_gen hN _ _ hρ'.1).1 (cp_gen hN _ _ hσ'.1).1,
    relEnt_sub _ _ _ (cp_gen hM _ _ hρ'.1).1 (cp_gen hM _ _ hσ'.1).1]
  exact h r _ _ hρ' hσ' hs'

lemma trace_single_one (i j : A) : (Matrix.single i j (1 : ℂ)).trace = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij; simp [Matrix.trace, Matrix.single_apply]
  · simp [Matrix.trace, Matrix.single_apply, hij]

lemma tensorMap_channel {A₁ A₂ C₁ C₂ : Type} [Fintype A₁] [DecidableEq A₁] [Fintype A₂]
    [DecidableEq A₂] [Fintype C₁] [DecidableEq C₁] [Fintype C₂] [DecidableEq C₂]
    {Φ₁ : SOp A₁ C₁} {Φ₂ : SOp A₂ C₂} (h₁ : IsChannel Φ₁) (h₂ : IsChannel Φ₂) :
    IsChannel (tensorMap Φ₁ Φ₂) := by
  refine ⟨⟨fun X Y => ?_, fun c X => ?_⟩, fun r X hX => ?_, fun X => ?_⟩
  · ext y y'
    simp only [tensorMap, Matrix.of_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  · ext y y'
    simp only [tensorMap, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  · rw [factor1 h₁.1 h₂.1]
    exact (cp_gen h₁.2.1 _ _ ((cp_gen h₂.2.1 _ _ (hX.submatrix _)).submatrix _)).submatrix _
  · have key : ∀ x x' : A₁ × A₂, ∑ y : C₁ × C₂,
        Φ₁ (Matrix.single x.1 x'.1 1) y.1 y.1 * Φ₂ (Matrix.single x.2 x'.2 1) y.2 y.2 =
          if x = x' then 1 else 0 := by
      intro x x'
      simp only [Fintype.sum_prod_type]
      rw [← Finset.sum_mul_sum]
      have t1 := h₁.2.2 (Matrix.single x.1 x'.1 1)
      have t2 := h₂.2.2 (Matrix.single x.2 x'.2 1)
      rw [trace_single_one] at t1 t2
      unfold Matrix.trace at t1 t2
      simp only [Matrix.diag_apply] at t1 t2
      rw [t1, t2]
      rcases x with ⟨a, b⟩
      rcases x' with ⟨a', b'⟩
      by_cases ha : a = a' <;> by_cases hb : b = b' <;> simp [ha, hb]
    have hx : ∀ x : A₁ × A₂, ∑ y : C₁ × C₂, ∑ x' : A₁ × A₂, X x x' *
        (Φ₁ (Matrix.single x.1 x'.1 1) y.1 y.1 * Φ₂ (Matrix.single x.2 x'.2 1) y.2 y.2) = X x x := by
      intro x
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, key]
      simp
    show (tensorMap Φ₁ Φ₂ X).trace = X.trace
    unfold Matrix.trace
    simp only [Matrix.diag_apply, tensorMap, Matrix.of_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun x _ => hx x)

/-- `Fin (n+1) → A ≃ A × (Fin n → A)` (head and tail). -/
def consE (n : ℕ) (A : Type) : (Fin (n + 1) → A) ≃ A × (Fin n → A) where
  toFun x := (x 0, Fin.tail x)
  invFun p := Fin.cons p.1 p.2
  left_inv x := Fin.cons_self_tail x
  right_inv p := by simp

lemma tensorPow_single (Φ : SOp A B) (n : ℕ) (u u' : Fin n → A) (z z' : Fin n → B) :
    tensorPow Φ n (Matrix.single u u' 1) z z' =
      ∏ i, Φ (Matrix.single (u i) (u' i) 1) (z i) (z' i) := by
  simp only [tensorPow, Matrix.of_apply, Matrix.single_apply, ite_and]
  simp

lemma tensorPow_succ (Φ : SOp A B) (n : ℕ) :
    tensorPow Φ (n + 1) = conj (consE n A) (consE n B) (tensorMap Φ (tensorPow Φ n)) := by
  funext X
  ext y y'
  simp only [conj, Matrix.submatrix_apply, tensorMap, Matrix.of_apply, tensorPow_single]
  simp only [tensorPow, Matrix.of_apply]
  refine Fintype.sum_equiv (consE n A) _ _ (fun x => ?_)
  refine Fintype.sum_equiv (consE n A) _ _ (fun x' => ?_)
  rw [Fin.prod_univ_succ]
  simp [consE, Fin.tail]

/-- `Fin 1 → A ≃ A`. -/
def oneE (A : Type) : (Fin 1 → A) ≃ A := Equiv.funUnique (Fin 1) A

lemma tensorPow_one {Φ : SOp A B} (h : IsCLinear Φ) :
    tensorPow Φ 1 = conj (oneE A) (oneE B) Φ := by
  funext X
  ext y y'
  simp only [conj, Matrix.submatrix_apply]
  rw [expand_apply h]
  simp only [tensorPow, Matrix.of_apply]
  refine Fintype.sum_equiv (oneE A) _ _ (fun x => ?_)
  refine Fintype.sum_equiv (oneE A) _ _ (fun x' => ?_)
  rw [Fin.prod_univ_one, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

end E

theorem part2 {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E]
    [DecidableEq E] (M : SOp A E) (N : SOp A B) (hM : IsChannel M) (hN : IsChannel N)
    (h : CRE M N) : ∀ n : ℕ, 1 ≤ n → CRE (tensorPow M n) (tensorPow N n) := by
  have key : ∀ n : ℕ, CRE (tensorPow M (n + 1)) (tensorPow N (n + 1)) ∧
      IsChannel (tensorPow M (n + 1)) ∧ IsChannel (tensorPow N (n + 1)) := by
    intro n
    induction n with
    | zero =>
      rw [show (0 : ℕ) + 1 = 1 from rfl, tensorPow_one hM.1, tensorPow_one hN.1]
      exact ⟨conj_cre h hM.2.1 hN.2.1 _ _ _, conj_channel hM _ _, conj_channel hN _ _⟩
    | succ k ih =>
      obtain ⟨ihc, ihM, ihN⟩ := ih
      rw [tensorPow_succ M (k + 1), tensorPow_succ N (k + 1)]
      have hcM := tensorMap_channel hM ihM
      have hcN := tensorMap_channel hN ihN
      exact ⟨conj_cre (part1 M N (tensorPow M (k + 1)) (tensorPow N (k + 1)) hM hN ihM ihN h ihc)
        hcM.2.1 hcN.2.1 _ _ _, conj_channel hcM _ _, conj_channel hcN _ _⟩
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact (key k).1

end S12W

open BenyOreshkov.AQEC (stinespringMap stinespringComp)

theorem solution :
    (∀ {A₁ A₂ B₁ B₂ E₁ E₂ : Type} [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂]
      [Fintype B₁] [DecidableEq B₁] [Fintype B₂] [DecidableEq B₂] [Fintype E₁] [DecidableEq E₁]
      [Fintype E₂] [DecidableEq E₂]
      (M₁ : SOp A₁ E₁) (N₁ : SOp A₁ B₁) (M₂ : SOp A₂ E₂) (N₂ : SOp A₂ B₂),
      IsChannel M₁ → IsChannel N₁ → IsChannel M₂ → IsChannel N₂ →
      CRE M₁ N₁ → CRE M₂ N₂ → CRE (tensorMap M₁ M₂) (tensorMap N₁ N₂)) ∧
    (∀ {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E]
      [DecidableEq E] (M : SOp A E) (N : SOp A B),
      IsChannel M → IsChannel N → CRE M N →
      ∀ n : ℕ, 1 ≤ n → CRE (tensorPow M n) (tensorPow N n)) := by
  refine ⟨?_, ?_⟩
  · intro A₁ A₂ B₁ B₂ E₁ E₂ _ _ _ _ _ _ _ _ _ _ _ _ M₁ N₁ M₂ N₂ hM₁ hN₁ hM₂ hN₂ h₁ h₂
    exact S12W.part1 M₁ N₁ M₂ N₂ hM₁ hN₁ hM₂ hN₂ h₁ h₂
  · intro A B E _ _ _ _ _ _ M N hM hN h
    exact S12W.part2 M N hM hN h
