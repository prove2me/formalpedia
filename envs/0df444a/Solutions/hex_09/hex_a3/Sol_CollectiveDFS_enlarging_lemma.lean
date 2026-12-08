-- Prove2me | solution 1 for CollectiveDFS.enlarging_lemma
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-08T00:33:15.70445+00:00
-- url     : https://prove2.me/submissions/44be0867-9131-4ca3-a157-18e4650a6d62

import Mathlib
import Definitions.hex_48.hex_90.Def_CollectiveDFS_IsSuOn
import Theorems.hex_69.hex_0b.Thm_CollectiveDFS_mixing_lemma

attribute [local instance 100] LieRing.ofAssociativeRing

open CollectiveDFS
open scoped Matrix

namespace EnlargingLemmaAux

private def suLie (ι : Type*) [Fintype ι] [DecidableEq ι] :
    LieSubalgebra ℝ (Matrix ι ι ℂ) where
  carrier := {M | Mᴴ = -M ∧ M.trace = 0}
  add_mem' := by
    rintro M N ⟨hM1, hM2⟩ ⟨hN1, hN2⟩
    exact ⟨by rw [Matrix.conjTranspose_add, hM1, hN1, neg_add],
      by rw [Matrix.trace_add, hM2, hN2, add_zero]⟩
  zero_mem' := by simp
  smul_mem' := by
    rintro r M ⟨hM1, hM2⟩
    have hsmul : (r • M : Matrix ι ι ℂ) = (r : ℂ) • M := by
      ext i j; simp [Complex.real_smul]
    refine ⟨?_, ?_⟩
    · change (r • M)ᴴ = -(r • M)
      rw [hsmul, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hM1, smul_neg]
    · change (r • M).trace = 0
      rw [hsmul, Matrix.trace_smul, hM2, smul_zero]
  lie_mem' := by
    rintro M N ⟨hM1, _⟩ ⟨hN1, _⟩
    refine ⟨?_, ?_⟩
    · change (M * N - N * M)ᴴ = -(M * N - N * M)
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hM1, hN1, neg_mul_neg, neg_mul_neg, neg_sub]
    · change (M * N - N * M).trace = 0
      rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

private def mX {ι : Type*} [DecidableEq ι] (a b : ι) : Matrix ι ι ℂ :=
  Matrix.single a b (1 : ℂ) + Matrix.single b a 1

private def mY {ι : Type*} [DecidableEq ι] (a b : ι) : Matrix ι ι ℂ :=
  Complex.I • Matrix.single a b (1 : ℂ) - Complex.I • Matrix.single b a 1

private def mZ {ι : Type*} [DecidableEq ι] (a b : ι) : Matrix ι ι ℂ :=
  Matrix.single a a (1 : ℂ) - Matrix.single b b 1

private lemma single_conjTranspose {ι : Type*} [DecidableEq ι] (a b : ι) :
    (Matrix.single a b (1 : ℂ))ᴴ = Matrix.single b a (1 : ℂ) := by
  ext p q
  simp [Matrix.conjTranspose_apply, Matrix.single, and_comm]

private lemma trace_single_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) (c : ℂ) :
    (Matrix.single a b c).trace = if a = b then c else 0 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.single, Matrix.of_apply]
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, Finset.sum_eq_single a]
    · simp
    · intro x _ hxa; simp [Ne.symm hxa]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · rw [if_neg hab]
    refine Finset.sum_eq_zero fun x _ => ?_
    simp only [ite_eq_right_iff]
    rintro ⟨rfl, rfl⟩
    exact absurd rfl hab

private lemma mX_isHermitian {ι : Type*} [DecidableEq ι] (a b : ι) : (mX a b).IsHermitian := by
  change (mX a b)ᴴ = mX a b
  rw [mX, Matrix.conjTranspose_add, single_conjTranspose, single_conjTranspose, add_comm]

private lemma mY_isHermitian {ι : Type*} [DecidableEq ι] (a b : ι) : (mY a b).IsHermitian := by
  change (mY a b)ᴴ = mY a b
  rw [mY, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    single_conjTranspose, single_conjTranspose, Complex.star_def, Complex.conj_I]
  ext p q
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma mZ_isHermitian {ι : Type*} [DecidableEq ι] (a b : ι) : (mZ a b).IsHermitian := by
  change (mZ a b)ᴴ = mZ a b
  rw [mZ, Matrix.conjTranspose_sub, single_conjTranspose, single_conjTranspose]

private lemma mX_trace {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) (hab : a ≠ b) :
    (mX a b).trace = 0 := by
  rw [mX, Matrix.trace_add, trace_single_eq, trace_single_eq, if_neg hab, if_neg hab.symm, add_zero]

private lemma mY_trace {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) (hab : a ≠ b) :
    (mY a b).trace = 0 := by
  rw [mY, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, trace_single_eq, trace_single_eq,
    if_neg hab, if_neg hab.symm, smul_zero, sub_self]

private lemma mZ_trace {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) :
    (mZ a b).trace = 0 := by
  rw [mZ, Matrix.trace_sub, trace_single_eq, trace_single_eq, if_pos rfl, if_pos rfl, sub_self]

private lemma toEuclideanLin_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M N : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanLin (M * N) ψ = Matrix.toEuclideanLin M (Matrix.toEuclideanLin N ψ) := by
  ext x
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanLin (1 : Matrix ι ι ℂ) ψ = ψ := by
  ext x
  simp

private lemma toEuclideanLin_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι) (c : ℂ) (ψ : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanLin (Matrix.single a b c) ψ =
      (c * ψ b) • EuclideanSpace.single a (1 : ℂ) := by
  ext x
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.single,
    Matrix.of_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  by_cases hxa : x = a
  · subst hxa
    rw [if_pos rfl, mul_one, Finset.sum_eq_single b]
    · simp
    · intro j _ hjb; simp [hjb.symm]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · rw [if_neg hxa, mul_zero]
    exact Finset.sum_eq_zero fun j _ => by simp [Ne.symm hxa]

private lemma isSuOn_of_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Submodule ℂ (EuclideanSpace ℂ ι)) (M : Matrix ι ι ℂ)
    (hH : M.IsHermitian) (hT : M.trace = 0)
    (hmap : ∀ ψ : EuclideanSpace ℂ ι, Matrix.toEuclideanLin M ψ ∈ U) :
    IsSuOn U M := by
  refine ⟨hH, fun ψ _ => hmap ψ, ?_, hT⟩
  intro ψ hψ
  rw [Submodule.mem_orthogonal] at hψ
  have h0 : inner ℂ (Matrix.toEuclideanLin M ψ) (Matrix.toEuclideanLin M ψ) = 0 := by
    have hself : inner ℂ (Matrix.toEuclideanLin M ψ) (Matrix.toEuclideanLin M ψ) =
        inner ℂ (Matrix.toEuclideanLin (Mᴴ * M) ψ) ψ := by
      have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint M
      rw [toEuclideanLin_mul_apply, hadj, LinearMap.adjoint_inner_left]
    rw [hself]
    have hM2 : Matrix.toEuclideanLin (Mᴴ * M) ψ ∈ U := by
      rw [toEuclideanLin_mul_apply, hH]
      exact hmap _
    exact hψ _ hM2
  exact inner_self_eq_zero.mp h0

private lemma exists_unitary_frame {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hd : 3 ≤ Fintype.card ι) (vi vj : EuclideanSpace ℂ ι) (hon : Orthonormal ℂ ![vi, vj]) :
    ∃ (i₀ j₀ k₀ : ι) (U : Matrix ι ι ℂ),
      i₀ ≠ j₀ ∧ i₀ ≠ k₀ ∧ j₀ ≠ k₀ ∧
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      Matrix.toEuclideanLin U (EuclideanSpace.single i₀ 1) = vi ∧
      Matrix.toEuclideanLin U (EuclideanSpace.single j₀ 1) = vj := by
  let eFin : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let i₀ : ι := eFin ⟨0, by omega⟩
  let j₀ : ι := eFin ⟨1, by omega⟩
  let k₀ : ι := eFin ⟨2, by omega⟩
  have hij : i₀ ≠ j₀ := by intro h; have := eFin.injective h; simp at this
  have hik : i₀ ≠ k₀ := by intro h; have := eFin.injective h; simp at this
  have hjk : j₀ ≠ k₀ := by intro h; have := eFin.injective h; simp at this
  let W : Submodule ℂ (EuclideanSpace ℂ ι) := Submodule.span ℂ (Set.range ![vi, vj])
  have hW_dim : Module.finrank ℂ W = 2 := by
    simpa [W] using finrank_span_eq_card hon.linearIndependent
  have hW_orth_dim : Module.finrank ℂ (Wᗮ : Submodule ℂ (EuclideanSpace ℂ ι)) =
      Fintype.card ι - 2 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal W
    have htot : Module.finrank ℂ (EuclideanSpace ℂ ι) = Fintype.card ι :=
      finrank_euclideanSpace
    omega
  let R := {x : ι // x ≠ i₀ ∧ x ≠ j₀}
  have hR_card : Fintype.card R = Module.finrank ℂ (Wᗮ : Submodule ℂ (EuclideanSpace ℂ ι)) := by
    rw [hW_orth_dim]
    have h1 : Fintype.card R = (Finset.univ.filter (fun x : ι => x ≠ i₀ ∧ x ≠ j₀)).card :=
      Fintype.card_subtype _
    rw [h1]
    have hfilt : Finset.univ.filter (fun x : ι => x ≠ i₀ ∧ x ≠ j₀) =
        (Finset.univ.erase i₀).erase j₀ := by
      ext x; simp [and_comm]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j₀⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]
    omega
  let eR : R ≃ Fin (Module.finrank ℂ (Wᗮ : Submodule ℂ (EuclideanSpace ℂ ι))) :=
    Fintype.equivOfCardEq (by simp [hR_card])
  let bW := stdOrthonormalBasis ℂ (Wᗮ : Submodule ℂ (EuclideanSpace ℂ ι))
  let v : ι → EuclideanSpace ℂ ι := fun x =>
    if hx1 : x = i₀ then vi
    else if hx2 : x = j₀ then vj
    else (bW (eR ⟨x, hx1, hx2⟩) : EuclideanSpace ℂ ι)
  have hvi_mem : vi ∈ W := Submodule.subset_span ⟨0, rfl⟩
  have hvj_mem : vj ∈ W := Submodule.subset_span ⟨1, rfl⟩
  have hvi_norm : ‖vi‖ = 1 := by simpa using hon.1 0
  have hvj_norm : ‖vj‖ = 1 := by simpa using hon.1 1
  have hvi_vj : inner ℂ vi vj = 0 := by simpa using hon.2 (show (0 : Fin 2) ≠ 1 by decide)
  have hvj_vi : inner ℂ vj vi = 0 := by simpa using hon.2 (show (1 : Fin 2) ≠ 0 by decide)
  have hv_i : v i₀ = vi := by simp [v]
  have hv_j : v j₀ = vj := by simp [v, hij.symm]
  have hv_on : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro x y
    by_cases hx1 : x = i₀
    · subst x
      rw [hv_i]
      by_cases hy1 : y = i₀
      · subst y; rw [hv_i, if_pos rfl, inner_self_eq_norm_sq_to_K, hvi_norm]; simp
      · by_cases hy2 : y = j₀
        · subst y; rw [hv_j, if_neg hij, hvi_vj]
        · simp only [v, dif_neg hy1, dif_neg hy2, if_neg (Ne.symm hy1)]
          exact (Submodule.mem_orthogonal W _).mp (bW (eR ⟨y, hy1, hy2⟩)).2 vi hvi_mem
    · by_cases hx2 : x = j₀
      · subst x
        rw [hv_j]
        by_cases hy1 : y = i₀
        · subst y; rw [hv_i, if_neg hij.symm, hvj_vi]
        · by_cases hy2 : y = j₀
          · subst y; rw [hv_j, if_pos rfl, inner_self_eq_norm_sq_to_K, hvj_norm]; simp
          · simp only [v, dif_neg hy1, dif_neg hy2, if_neg (Ne.symm hy2)]
            exact (Submodule.mem_orthogonal W _).mp (bW (eR ⟨y, hy1, hy2⟩)).2 vj hvj_mem
      · by_cases hy1 : y = i₀
        · subst y
          rw [hv_i]
          simp only [v, dif_neg hx1, dif_neg hx2, if_neg hx1]
          exact (Submodule.mem_orthogonal' W _).mp (bW (eR ⟨x, hx1, hx2⟩)).2 vi hvi_mem
        · by_cases hy2 : y = j₀
          · subst y
            rw [hv_j]
            simp only [v, dif_neg hx1, dif_neg hx2, if_neg hx2]
            exact (Submodule.mem_orthogonal' W _).mp (bW (eR ⟨x, hx1, hx2⟩)).2 vj hvj_mem
          · simp only [v, dif_neg hx1, dif_neg hx2, dif_neg hy1, dif_neg hy2]
            have horth := (orthonormal_iff_ite.mp bW.orthonormal)
              (eR ⟨x, hx1, hx2⟩) (eR ⟨y, hy1, hy2⟩)
            have heq : (eR ⟨x, hx1, hx2⟩ = eR ⟨y, hy1, hy2⟩) ↔ x = y := by
              constructor
              · intro h; exact congrArg Subtype.val (eR.injective h)
              · intro h; subst h; rfl
            simpa [heq] using horth
  let U : Matrix ι ι ℂ := Matrix.of fun x y => v y x
  have hU1 : Uᴴ * U = 1 := by
    ext y z
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner : ∑ x : ι, Uᴴ y x * U x z = inner ℂ (v y) (v z) := by
      simp [U, Matrix.conjTranspose_apply, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, mul_comm]
    rw [hinner]
    exact (orthonormal_iff_ite.mp hv_on) y z
  have hU2 : U * Uᴴ = 1 := mul_eq_one_comm.mp hU1
  have hU_col : ∀ y : ι, Matrix.toEuclideanLin U (EuclideanSpace.single y 1) = v y := by
    intro y
    ext x
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      PiLp.single_apply, U, Matrix.of_apply]
    rw [Finset.sum_eq_single y]
    · simp
    · intro z _ hzy; simp [hzy]
    · intro hy; exact absurd (Finset.mem_univ y) hy
  refine ⟨i₀, j₀, k₀, U, hij, hik, hjk, hU1, hU2, ?_, ?_⟩
  · rw [hU_col i₀, hv_i]
  · rw [hU_col j₀, hv_j]

private lemma isSuOn_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU1 : Uᴴ * U = 1)
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) (M : Matrix ι ι ℂ)
    (hM : IsSuOn S M) :
    IsSuOn (S.map (Matrix.toEuclideanLin U)) (U * M * Uᴴ) := by
  rcases hM with ⟨hH, hmap, horth, hT⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (U * M * Uᴴ)ᴴ = U * M * Uᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hH, Matrix.mul_assoc]
  · rintro _ ⟨ψ, hψ, rfl⟩
    refine ⟨Matrix.toEuclideanLin M ψ, hmap ψ hψ, ?_⟩
    rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply Uᴴ U,
      hU1, toEuclideanLin_one_apply, ← toEuclideanLin_mul_apply]
  · intro ψ hψ
    have hUψ : Matrix.toEuclideanLin Uᴴ ψ ∈ Sᗮ := by
      rw [Submodule.mem_orthogonal] at hψ ⊢
      intro φ hφ
      have h1 := hψ (Matrix.toEuclideanLin U φ) ⟨φ, hφ, rfl⟩
      rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
      exact h1
    rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, horth _ hUψ, map_zero]
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU1, one_mul, hT]

private lemma map_orth_eq_orth_map {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) :
    (Sᗮ).map (Matrix.toEuclideanLin U) = (S.map (Matrix.toEuclideanLin U))ᗮ := by
  ext ψ
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    have hφ' : φ ∈ Sᗮ := hφ
    rw [Submodule.mem_orthogonal] at hφ' ⊢
    rintro _ ⟨x, hx, rfl⟩
    have hinner : inner ℂ (Matrix.toEuclideanLin U x) (Matrix.toEuclideanLin U φ) =
        inner ℂ x φ := by
      rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        ← toEuclideanLin_mul_apply, hU1, toEuclideanLin_one_apply]
    rw [hinner]
    exact hφ' x hx
  · intro hψ
    refine ⟨Matrix.toEuclideanLin Uᴴ ψ, ?_, ?_⟩
    · show Matrix.toEuclideanLin Uᴴ ψ ∈ Sᗮ
      rw [Submodule.mem_orthogonal] at hψ ⊢
      intro x hx
      have h1 := hψ (Matrix.toEuclideanLin U x) ⟨x, hx, rfl⟩
      rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
      exact h1
    · rw [← toEuclideanLin_mul_apply, hU2, toEuclideanLin_one_apply]

private lemma lie_iX_iX {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b k : ι) (hab : a ≠ b) (hak : a ≠ k) (hbk : b ≠ k) :
    ⁅Complex.I • mX a k, Complex.I • mX b k⁆ = Complex.I • mY a b := by
  change (Complex.I • mX a k) * (Complex.I • mX b k) -
    (Complex.I • mX b k) * (Complex.I • mX a k) = Complex.I • mY a b
  have h1 : mX a k * mX b k = Matrix.single a b 1 := by
    simp [mX, add_mul, mul_add, hab, hak, hbk.symm]
  have h2 : mX b k * mX a k = Matrix.single b a 1 := by
    simp [mX, add_mul, mul_add, hab.symm, hbk, hak.symm]
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
    h1, h2, Complex.I_mul_I, neg_one_smul, neg_one_smul]
  ext p q
  simp only [mY, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  calc
    -Matrix.single a b 1 p q - -Matrix.single b a 1 p q
        = (Complex.I * Complex.I) * (Matrix.single a b 1 p q - Matrix.single b a 1 p q) := by
            rw [Complex.I_mul_I]; ring
    _ = Complex.I * (Complex.I * Matrix.single a b 1 p q - Complex.I * Matrix.single b a 1 p q) := by
            ring

private lemma lie_iX_iY {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b k : ι) (hab : a ≠ b) (hak : a ≠ k) (hbk : b ≠ k) :
    ⁅Complex.I • mX a k, Complex.I • mY b k⁆ = Complex.I • mX a b := by
  change (Complex.I • mX a k) * (Complex.I • mY b k) -
    (Complex.I • mY b k) * (Complex.I • mX a k) = Complex.I • mX a b
  have hY : Complex.I • mY b k = Matrix.single k b (1 : ℂ) - Matrix.single b k 1 := by
    ext p q
    simp only [mY, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    calc
      Complex.I * (Complex.I * Matrix.single b k 1 p q - Complex.I * Matrix.single k b 1 p q)
          = (Complex.I * Complex.I) * (Matrix.single b k 1 p q - Matrix.single k b 1 p q) := by ring
      _ = Matrix.single k b 1 p q - Matrix.single b k 1 p q := by rw [Complex.I_mul_I]; ring
  rw [hY]
  have h1 : mX a k * (Matrix.single k b (1 : ℂ) - Matrix.single b k 1) = Matrix.single a b 1 := by
    simp [mX, add_mul, mul_sub, hab, hak, hbk.symm]
  have h2 : (Matrix.single k b (1 : ℂ) - Matrix.single b k 1) * mX a k = -Matrix.single b a 1 := by
    simp [mX, sub_mul, mul_add, hab.symm, hbk, hak.symm]
  rw [Matrix.smul_mul, Matrix.mul_smul, h1, h2, smul_neg, sub_neg_eq_add, ← smul_add, mX]

private lemma lie_iZ_iX {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b k : ι) (hab : a ≠ b) (hak : a ≠ k) (hbk : b ≠ k) :
    ⁅Complex.I • mZ b k, Complex.I • mX a b⁆ = -(Complex.I • mY a b) := by
  change (Complex.I • mZ b k) * (Complex.I • mX a b) -
    (Complex.I • mX a b) * (Complex.I • mZ b k) = -(Complex.I • mY a b)
  have h1 : mZ b k * mX a b = Matrix.single b a 1 := by
    simp [mZ, mX, sub_mul, mul_add, hab, hab.symm, hak, hak.symm, hbk, hbk.symm]
  have h2 : mX a b * mZ b k = Matrix.single a b 1 := by
    simp [mZ, mX, add_mul, mul_sub, hab, hab.symm, hak, hak.symm, hbk, hbk.symm]
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
    h1, h2, Complex.I_mul_I, neg_one_smul, neg_one_smul]
  ext p q
  simp only [mY, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  calc
    -Matrix.single b a 1 p q - -Matrix.single a b 1 p q
        = -(Complex.I * Complex.I) * (Matrix.single a b 1 p q - Matrix.single b a 1 p q) := by
            rw [Complex.I_mul_I]; ring
    _ = -(Complex.I * (Complex.I * Matrix.single a b 1 p q - Complex.I * Matrix.single b a 1 p q)) := by
            ring

private lemma lie_iZ_iY {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b k : ι) (hab : a ≠ b) (hak : a ≠ k) (hbk : b ≠ k) :
    ⁅Complex.I • mZ b k, Complex.I • mY a b⁆ = Complex.I • mX a b := by
  change (Complex.I • mZ b k) * (Complex.I • mY a b) -
    (Complex.I • mY a b) * (Complex.I • mZ b k) = Complex.I • mX a b
  have hY : Complex.I • mY a b = Matrix.single b a (1 : ℂ) - Matrix.single a b 1 := by
    ext p q
    simp only [mY, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    calc
      Complex.I * (Complex.I * Matrix.single a b 1 p q - Complex.I * Matrix.single b a 1 p q)
          = (Complex.I * Complex.I) * (Matrix.single a b 1 p q - Matrix.single b a 1 p q) := by ring
      _ = Matrix.single b a 1 p q - Matrix.single a b 1 p q := by rw [Complex.I_mul_I]; ring
  rw [hY]
  have h1 : mZ b k * (Matrix.single b a (1 : ℂ) - Matrix.single a b 1) = Matrix.single b a 1 := by
    simp [mZ, sub_mul, mul_sub, hab, hab.symm, hak, hak.symm, hbk, hbk.symm]
  have h2 : (Matrix.single b a (1 : ℂ) - Matrix.single a b 1) * mZ b k = -Matrix.single a b 1 := by
    simp [mZ, sub_mul, mul_sub, hab, hab.symm, hak, hak.symm, hbk, hbk.symm]
  rw [Matrix.smul_mul, Matrix.mul_smul, h1, h2, smul_neg, sub_neg_eq_add, ← smul_add, mX, add_comm]

private lemma lie_iX_iY_same {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι) (hab : a ≠ b) :
    ⁅Complex.I • mX a b, Complex.I • mY a b⁆ = (2 : ℝ) • (Complex.I • mZ a b) := by
  change (Complex.I • mX a b) * (Complex.I • mY a b) -
    (Complex.I • mY a b) * (Complex.I • mX a b) = (2 : ℝ) • (Complex.I • mZ a b)
  have hY : Complex.I • mY a b = Matrix.single b a (1 : ℂ) - Matrix.single a b 1 := by
    ext p q
    simp only [mY, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    calc
      Complex.I * (Complex.I * Matrix.single a b 1 p q - Complex.I * Matrix.single b a 1 p q)
          = (Complex.I * Complex.I) * (Matrix.single a b 1 p q - Matrix.single b a 1 p q) := by ring
      _ = Matrix.single b a 1 p q - Matrix.single a b 1 p q := by rw [Complex.I_mul_I]; ring
  rw [hY]
  have h1 : mX a b * (Matrix.single b a (1 : ℂ) - Matrix.single a b 1) = mZ a b := by
    simp [mX, mZ, add_mul, mul_sub, hab, hab.symm]
  have h2 : (Matrix.single b a (1 : ℂ) - Matrix.single a b 1) * mX a b = -mZ a b := by
    rw [mX, mZ, sub_mul, mul_add, mul_add]
    simp [hab, hab.symm, sub_eq_add_neg, add_comm]
  rw [Matrix.smul_mul, Matrix.mul_smul, h1, h2, smul_neg, sub_neg_eq_add]
  ext p q
  simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  push_cast
  ring

private lemma mX_isSuOn_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι) (hab : a ≠ b) :
    IsSuOn (Submodule.span ℂ {EuclideanSpace.single a (1 : ℂ), EuclideanSpace.single b (1 : ℂ)})
      (mX a b) := by
  refine isSuOn_of_support _ _ (mX_isHermitian a b) (mX_trace a b hab) fun ψ => ?_
  rw [mX, map_add, LinearMap.add_apply, toEuclideanLin_single, toEuclideanLin_single]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

private lemma mY_isSuOn_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι) (hab : a ≠ b) :
    IsSuOn (Submodule.span ℂ {EuclideanSpace.single a (1 : ℂ), EuclideanSpace.single b (1 : ℂ)})
      (mY a b) := by
  refine isSuOn_of_support _ _ (mY_isHermitian a b) (mY_trace a b hab) fun ψ => ?_
  rw [mY, map_sub, LinearMap.sub_apply, map_smul, map_smul,
    LinearMap.smul_apply, LinearMap.smul_apply,
    toEuclideanLin_single, toEuclideanLin_single]
  exact Submodule.sub_mem _
    (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
    (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))

private lemma mX_isSuOn_orth {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ a b : ι) (hab : a ≠ b) (hai : a ≠ i₀) (hbi : b ≠ i₀) :
    IsSuOn (Submodule.span ℂ {EuclideanSpace.single i₀ (1 : ℂ)})ᗮ (mX a b) := by
  refine isSuOn_of_support _ _ (mX_isHermitian a b) (mX_trace a b hab) fun ψ => ?_
  rw [Submodule.mem_orthogonal]
  intro φ hφ
  rw [Submodule.mem_span_singleton] at hφ
  rcases hφ with ⟨c, rfl⟩
  rw [mX, map_add, LinearMap.add_apply, toEuclideanLin_single,
    toEuclideanLin_single, inner_add_right, inner_smul_right, inner_smul_right,
    inner_smul_left, inner_smul_left]
  simp [EuclideanSpace.inner_single_left, PiLp.single_apply, hai, hbi,
    Ne.symm hai, Ne.symm hbi]

private lemma mZ_isSuOn_orth {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ a b : ι) (hai : a ≠ i₀) (hbi : b ≠ i₀) :
    IsSuOn (Submodule.span ℂ {EuclideanSpace.single i₀ (1 : ℂ)})ᗮ (mZ a b) := by
  refine isSuOn_of_support _ _ (mZ_isHermitian a b) (mZ_trace a b) fun ψ => ?_
  rw [Submodule.mem_orthogonal]
  intro φ hφ
  rw [Submodule.mem_span_singleton] at hφ
  rcases hφ with ⟨c, rfl⟩
  rw [mZ, map_sub, LinearMap.sub_apply, toEuclideanLin_single,
    toEuclideanLin_single, inner_sub_right, inner_smul_right, inner_smul_right,
    inner_smul_left, inner_smul_left]
  simp [EuclideanSpace.inner_single_left, PiLp.single_apply, hai, hbi,
    Ne.symm hai, Ne.symm hbi]

private def conjLieHom {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU1 : Uᴴ * U = 1) :
    Matrix ι ι ℂ →ₗ⁅ℝ⁆ Matrix ι ι ℂ where
  toFun M := U * M * Uᴴ
  map_add' M N := by simp [mul_add, add_mul]
  map_smul' r M := by
    have h1 : (r • M : Matrix ι ι ℂ) = (r : ℂ) • M := by ext p q; simp [Complex.real_smul]
    have h2 : (r • (U * M * Uᴴ) : Matrix ι ι ℂ) = (r : ℂ) • (U * M * Uᴴ) := by
      ext p q; simp [Complex.real_smul]
    change U * (r • M) * Uᴴ = r • (U * M * Uᴴ)
    rw [h1, h2, Matrix.mul_smul, Matrix.smul_mul]
  map_lie' {M N} := by
    change U * (M * N - N * M) * Uᴴ =
      (U * M * Uᴴ) * (U * N * Uᴴ) - (U * N * Uᴴ) * (U * M * Uᴴ)
    have hMN : (U * M * Uᴴ) * (U * N * Uᴴ) = U * (M * N) * Uᴴ := by
      calc (U * M * Uᴴ) * (U * N * Uᴴ)
          = U * M * (Uᴴ * U) * N * Uᴴ := by simp [Matrix.mul_assoc]
        _ = U * (M * N) * Uᴴ := by rw [hU1]; simp [Matrix.mul_assoc]
    have hNM : (U * N * Uᴴ) * (U * M * Uᴴ) = U * (N * M) * Uᴴ := by
      calc (U * N * Uᴴ) * (U * M * Uᴴ)
          = U * N * (Uᴴ * U) * M * Uᴴ := by simp [Matrix.mul_assoc]
        _ = U * (N * M) * Uᴴ := by rw [hU1]; simp [Matrix.mul_assoc]
    rw [hMN, hNM, mul_sub, sub_mul]

end EnlargingLemmaAux

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (hd : 3 ≤ Fintype.card ι)
    (vi vj : EuclideanSpace ℂ ι) (hon : Orthonormal ℂ ![vi, vj]) (A : Matrix ι ι ℂ) :
    Complex.I • A ∈ LieSubalgebra.lieSpan ℝ (Matrix ι ι ℂ)
        {M | ∃ a b : Matrix ι ι ℂ, IsSuOn (Submodule.span ℂ {vi})ᗮ a ∧
          IsSuOn (Submodule.span ℂ {vi, vj}) b ∧ M = ⁅Complex.I • a, Complex.I • b⁆} ↔
      A.IsHermitian ∧ A.trace = 0 := by
  set G := {M : Matrix ι ι ℂ | ∃ a b : Matrix ι ι ℂ, IsSuOn (Submodule.span ℂ {vi})ᗮ a ∧
    IsSuOn (Submodule.span ℂ {vi, vj}) b ∧ M = ⁅Complex.I • a, Complex.I • b⁆}
  set L := LieSubalgebra.lieSpan ℝ (Matrix ι ι ℂ) G
  constructor
  · intro hmem
    have hle : L ≤ EnlargingLemmaAux.suLie ι := by
      rw [LieSubalgebra.lieSpan_le]
      rintro M ⟨a, b, ha, hb, rfl⟩
      have ha_su : Complex.I • a ∈ EnlargingLemmaAux.suLie ι := by
        refine ⟨?_, ?_⟩
        · change (Complex.I • a)ᴴ = -(Complex.I • a)
          rw [Matrix.conjTranspose_smul, ha.1, Complex.star_def, Complex.conj_I, neg_smul]
        · rw [Matrix.trace_smul, ha.2.2.2, smul_zero]
      have hb_su : Complex.I • b ∈ EnlargingLemmaAux.suLie ι := by
        refine ⟨?_, ?_⟩
        · change (Complex.I • b)ᴴ = -(Complex.I • b)
          rw [Matrix.conjTranspose_smul, hb.1, Complex.star_def, Complex.conj_I, neg_smul]
        · rw [Matrix.trace_smul, hb.2.2.2, smul_zero]
      exact (EnlargingLemmaAux.suLie ι).lie_mem ha_su hb_su
    have ⟨hH, hT⟩ := hle hmem
    refine ⟨?_, ?_⟩
    · change Aᴴ = A
      have hH' : (-Complex.I) • Aᴴ = -(Complex.I • A) := by
        simpa [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I] using hH
      have hH'' : Complex.I • Aᴴ = Complex.I • A := by
        simpa [neg_smul] using hH'
      have := congrArg (fun M : Matrix ι ι ℂ => (-Complex.I) • M) hH''
      simpa [smul_smul, Complex.I_mul_I] using this
    · have hT' : Complex.I * A.trace = 0 := by
        simpa [Matrix.trace_smul] using hT
      exact (mul_eq_zero.mp hT').resolve_left Complex.I_ne_zero
  · rintro ⟨hH, hT⟩
    obtain ⟨i₀, j₀, k₀, U, hij, hik, hjk, hU1, hU2, hUi, hUj⟩ :=
      EnlargingLemmaAux.exists_unitary_frame hd vi vj hon
    let Φ := EnlargingLemmaAux.conjLieHom U hU1
    let e_i := EuclideanSpace.single i₀ (1 : ℂ)
    let e_j := EuclideanSpace.single j₀ (1 : ℂ)
    have hmap_single : (Submodule.span ℂ {e_i}).map (Matrix.toEuclideanLin U) =
        Submodule.span ℂ {vi} := by
      rw [Submodule.map_span, Set.image_singleton, hUi]
    have hmap_orth : (Submodule.span ℂ {e_i})ᗮ.map (Matrix.toEuclideanLin U) =
        (Submodule.span ℂ {vi})ᗮ := by
      rw [EnlargingLemmaAux.map_orth_eq_orth_map U hU1 hU2, hmap_single]
    have hmap_pair : (Submodule.span ℂ {e_i, e_j}).map (Matrix.toEuclideanLin U) =
        Submodule.span ℂ {vi, vj} := by
      rw [Submodule.map_span, Set.image_pair, hUi, hUj]
    have hΦ_gen : ∀ a b : Matrix ι ι ℂ,
        IsSuOn (Submodule.span ℂ {e_i})ᗮ a →
        IsSuOn (Submodule.span ℂ {e_i, e_j}) b →
        Φ ⁅Complex.I • a, Complex.I • b⁆ ∈ L := by
      intro a b ha hb
      have ha' : IsSuOn (Submodule.span ℂ {vi})ᗮ (U * a * Uᴴ) := by
        rw [← hmap_orth]; exact EnlargingLemmaAux.isSuOn_conj U hU1 _ _ ha
      have hb' : IsSuOn (Submodule.span ℂ {vi, vj}) (U * b * Uᴴ) := by
        rw [← hmap_pair]; exact EnlargingLemmaAux.isSuOn_conj U hU1 _ _ hb
      have hΦ_smul : ∀ M : Matrix ι ι ℂ, Φ (Complex.I • M) = Complex.I • (U * M * Uᴴ) := fun M => by
        change U * (Complex.I • M) * Uᴴ = Complex.I • (U * M * Uᴴ)
        rw [Matrix.mul_smul, Matrix.smul_mul]
      rw [LieHom.map_lie, hΦ_smul, hΦ_smul]
      exact LieSubalgebra.subset_lieSpan ⟨U * a * Uᴴ, U * b * Uᴴ, ha', hb', rfl⟩
    let L' : LieSubalgebra ℝ (Matrix ι ι ℂ) := L.comap Φ
    have hmem_L' : ∀ a b : Matrix ι ι ℂ,
        IsSuOn (Submodule.span ℂ {e_i})ᗮ a →
        IsSuOn (Submodule.span ℂ {e_i, e_j}) b →
        ⁅Complex.I • a, Complex.I • b⁆ ∈ L' := fun a b ha hb => hΦ_gen a b ha hb
    have hmix_le : LieSubalgebra.lieSpan ℝ (Matrix ι ι ℂ)
        {M | ∃ i ∈ ({i₀} : Set ι), ∃ j ∉ ({i₀} : Set ι),
          M = Complex.I • (Matrix.single i j (1 : ℂ) + Matrix.single j i 1) ∨
          M = Complex.I • (Complex.I • Matrix.single i j (1 : ℂ) - Complex.I • Matrix.single j i 1) ∨
          M = Complex.I • (Matrix.single i i (1 : ℂ) - Matrix.single j j 1)} ≤ L' := by
      rw [LieSubalgebra.lieSpan_le]
      rintro M ⟨i, hi, k, hk, hM⟩
      have hi_eq : i = i₀ := Set.mem_singleton_iff.mp hi
      subst i
      have hki : k ≠ i₀ := fun h => hk (Set.mem_singleton_iff.mpr h)
      have hX_k : Complex.I • EnlargingLemmaAux.mX i₀ k ∈ L' := by
        by_cases hkj : k = j₀
        · subst k
          rw [← EnlargingLemmaAux.lie_iZ_iY i₀ j₀ k₀ hij hik hjk]
          exact hmem_L' _ _ (EnlargingLemmaAux.mZ_isSuOn_orth i₀ j₀ k₀ hij.symm hik.symm)
            (EnlargingLemmaAux.mY_isSuOn_pair i₀ j₀ hij)
        · have h1 : Complex.I • EnlargingLemmaAux.mX k i₀ = Complex.I • EnlargingLemmaAux.mX i₀ k := by
            simp [EnlargingLemmaAux.mX, add_comm]
          rw [← h1, ← EnlargingLemmaAux.lie_iX_iY k i₀ j₀ hki hkj hij]
          exact hmem_L' _ _ (EnlargingLemmaAux.mX_isSuOn_orth i₀ k j₀ hkj hki hij.symm)
            (EnlargingLemmaAux.mY_isSuOn_pair i₀ j₀ hij)
      have hY_k : Complex.I • EnlargingLemmaAux.mY i₀ k ∈ L' := by
        by_cases hkj : k = j₀
        · subst k
          have hneg : -(Complex.I • EnlargingLemmaAux.mY i₀ j₀) ∈ L' := by
            rw [← EnlargingLemmaAux.lie_iZ_iX i₀ j₀ k₀ hij hik hjk]
            exact hmem_L' _ _ (EnlargingLemmaAux.mZ_isSuOn_orth i₀ j₀ k₀ hij.symm hik.symm)
              (EnlargingLemmaAux.mX_isSuOn_pair i₀ j₀ hij)
          simpa using L'.neg_mem hneg
        · have hneg : -(Complex.I • EnlargingLemmaAux.mY i₀ k) =
              Complex.I • EnlargingLemmaAux.mY k i₀ := by
            ext p q; simp [EnlargingLemmaAux.mY]; ring
          have hmem_neg : -(Complex.I • EnlargingLemmaAux.mY i₀ k) ∈ L' := by
            rw [hneg, ← EnlargingLemmaAux.lie_iX_iX k i₀ j₀ hki hkj hij]
            exact hmem_L' _ _ (EnlargingLemmaAux.mX_isSuOn_orth i₀ k j₀ hkj hki hij.symm)
              (EnlargingLemmaAux.mX_isSuOn_pair i₀ j₀ hij)
          simpa using L'.neg_mem hmem_neg
      have hZ_k : Complex.I • EnlargingLemmaAux.mZ i₀ k ∈ L' := by
        have h2 : (2 : ℝ) • (Complex.I • EnlargingLemmaAux.mZ i₀ k) ∈ L' := by
          rw [← EnlargingLemmaAux.lie_iX_iY_same i₀ k hki.symm]
          exact L'.lie_mem hX_k hY_k
        have hhalf := L'.smul_mem ((1 / 2 : ℝ)) h2
        simpa [smul_smul] using hhalf
      rcases hM with rfl | rfl | rfl
      · exact hX_k
      · exact hY_k
      · exact hZ_k
    let B : Matrix ι ι ℂ := Uᴴ * A * U
    have hBH : B.IsHermitian := by
      change (Uᴴ * A * U)ᴴ = Uᴴ * A * U
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hH, Matrix.mul_assoc]
    have hBT : B.trace = 0 := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU2, one_mul, hT]
    have hB_mix : Complex.I • B ∈ LieSubalgebra.lieSpan ℝ (Matrix ι ι ℂ)
        {M | ∃ i ∈ ({i₀} : Set ι), ∃ j ∉ ({i₀} : Set ι),
          M = Complex.I • (Matrix.single i j (1 : ℂ) + Matrix.single j i 1) ∨
          M = Complex.I • (Complex.I • Matrix.single i j (1 : ℂ) - Complex.I • Matrix.single j i 1) ∨
          M = Complex.I • (Matrix.single i i (1 : ℂ) - Matrix.single j j 1)} := by
      rw [CollectiveDFS.mixing_lemma ({i₀} : Set ι) ⟨i₀, rfl⟩ ⟨j₀, by simp [hij.symm]⟩ B]
      exact ⟨hBH, hBT⟩
    have hB_L' : Complex.I • B ∈ L' := hmix_le hB_mix
    have hΦB : Φ (Complex.I • B) = Complex.I • A := by
      change U * (Complex.I • (Uᴴ * A * U)) * Uᴴ = Complex.I • A
      rw [Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      calc U * (Uᴴ * A * U) * Uᴴ
          = (U * Uᴴ) * A * (U * Uᴴ) := by simp [Matrix.mul_assoc]
        _ = A := by rw [hU2, one_mul, mul_one]
    rw [← hΦB]
    exact hB_L'
