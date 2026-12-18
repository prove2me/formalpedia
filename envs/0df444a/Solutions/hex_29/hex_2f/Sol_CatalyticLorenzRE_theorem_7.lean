-- Prove2me | solution 1 for CatalyticLorenzRE.theorem_7
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:49:43.822245+00:00
-- url     : https://prove2.me/submissions/6cbca879-dfa4-46ea-a2f7-eb68e8272e11
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs
import Definitions.hex_2a.hex_0a.Def_CatalyticLorenzRE_Functionals
import Theorems.hex_18.hex_27.Thm_CatalyticLorenzRE_eq_31
import Theorems.hex_84.hex_d6.Thm_CatalyticLorenzRE_eq_25
import Theorems.hex_39.hex_cf.Thm_CatalyticLorenzRE_lemma_14

open Matrix MeasureTheory
open scoped ComplexOrder

open CatalyticLorenzRE

namespace T7

section cfcdiag
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma diag_mem_spectrum (v : ι → ℝ) (i : ι) :
    v i ∈ spectrum ℝ (diagonal (fun j => (v j : ℂ))) := by
  apply spectrum.of_algebraMap_mem ℂ
  rw [spectrum_diagonal]
  exact ⟨i, rfl⟩

noncomputable def diagAux (v : ι → ℝ) :
    C(spectrum ℝ (diagonal (fun j => (v j : ℂ))), ℝ) →⋆ₐ[ℝ] Matrix ι ι ℂ where
  toFun g := diagonal (fun i => ((g ⟨v i, diag_mem_spectrum v i⟩ : ℝ) : ℂ))
  map_zero' := by simp
  map_one' := by simp
  map_mul' f g := by simp [diagonal_mul_diagonal]
  map_add' f g := by simp [diagonal_add]
  commutes' r := by simp [Matrix.algebraMap_eq_diagonal]
  map_star' f := by
    simp only [star_trivial, star_eq_conjTranspose, diagonal_conjTranspose]
    congr 1; funext i; simp

lemma cfc_diag (v : ι → ℝ) (f : ℝ → ℝ) :
    cfc f (diagonal (fun j => (v j : ℂ))) = diagonal (fun j => ((f (v j) : ℝ) : ℂ)) := by
  have hA : IsSelfAdjoint (diagonal (fun j => (v j : ℂ))) := by
    rw [IsSelfAdjoint, star_eq_conjTranspose, diagonal_conjTranspose]
    congr 1; funext j; simp
  have h0 : FiniteDimensional ℝ C(spectrum ℝ (diagonal (fun j => (v j : ℂ))), ℝ) :=
    FiniteDimensional.of_injective (ContinuousMap.coeFnLinearMap ℝ (M := ℝ)) DFunLike.coe_injective
  have hcont : Continuous (diagAux v) :=
    LinearMap.continuous_of_finiteDimensional (diagAux v).toLinearMap
  have hid : diagAux v (.restrict (spectrum ℝ _) (.id ℝ)) = diagonal (fun j => (v j : ℂ)) := rfl
  have := cfcHom_eq_of_continuous_of_map_id hA (diagAux v) hcont hid
  rw [cfc_apply f _ hA (by rw [continuousOn_iff_continuous_domRestrict]; fun_prop), this]
  rfl

end cfcdiag

lemma umegaki_binary (t : ℝ) :
    umegaki (CPair.binary t).toPair = -Real.logb 2 t := by
  unfold umegaki CPair.toPair CPair.binary
  simp only
  rw [cfc_diag, cfc_diag, diagonal_mul_diagonal, diagonal_mul_diagonal, trace_diagonal,
    trace_diagonal]
  simp [Fin.sum_univ_two, Real.logb]
  ring

section klein
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma klein_scalar (p q : ℝ) (hp : 0 ≤ p) (hq : 0 < q) :
    p - q ≤ p * Real.log p - p * Real.log q := by
  rcases hp.lt_or_eq with hp | hp
  · have h := Real.one_sub_inv_le_log_of_pos (div_pos hp hq)
    rw [Real.log_div hp.ne' hq.ne', inv_div] at h
    have h2 := mul_le_mul_of_nonneg_left h hp.le
    have e : p * (1 - q / p) = p - q := by field_simp
    rw [e] at h2
    linarith
  · subst hp; simp; linarith

lemma herm_conj_eq {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      star (hA.eigenvectorUnitary : Matrix ι ι ℂ) := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply]
  rfl

lemma herm_cfc_eq {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A = (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) *
      star (hA.eigenvectorUnitary : Matrix ι ι ℂ) := by
  rw [hA.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

end klein

section klein2
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma unit_mul_star (U : unitary (Matrix ι ι ℂ)) :
    (U : Matrix ι ι ℂ) * star (U : Matrix ι ι ℂ) = 1 := Unitary.mul_star_self_of_mem U.2

lemma unit_star_mul (U : unitary (Matrix ι ι ℂ)) :
    star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) = 1 := Unitary.star_mul_self_of_mem U.2

lemma trace_conj_conj (U V : Matrix ι ι ℂ) (a b : ι → ℂ) :
    (U * diagonal a * star U * (V * diagonal b * star V)).trace =
      ∑ i, ∑ j, a i * b j * ((star U * V) i j * star ((star U * V) i j)) := by
  have e : (U * diagonal a * star U * (V * diagonal b * star V)).trace =
      (diagonal a * (star U * V) * diagonal b * star (star U * V)).trace := by
    rw [star_mul, star_star]
    rw [show U * diagonal a * star U * (V * diagonal b * star V) =
      U * (diagonal a * star U * V * diagonal b * star V) by simp only [mul_assoc]]
    rw [trace_mul_comm]
    simp only [mul_assoc]
  rw [e]
  generalize star U * V = W
  rw [trace]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [diag_apply, mul_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_diagonal, diagonal_mul, star_apply]
  ring

lemma trace_conj_self (U : Matrix ι ι ℂ) (hU : star U * U = 1) (a b : ι → ℂ) :
    (U * diagonal a * star U * (U * diagonal b * star U)).trace = ∑ i, a i * b i := by
  have e : (U * diagonal a * star U * (U * diagonal b * star U)).trace =
      (diagonal a * (star U * U) * diagonal b * (star U * U)).trace := by
    rw [show U * diagonal a * star U * (U * diagonal b * star U) =
      U * (diagonal a * star U * U * diagonal b * star U) by simp only [mul_assoc]]
    rw [trace_mul_comm]
    simp only [mul_assoc]
  rw [e, hU, mul_one, mul_one, diagonal_mul_diagonal, trace_diagonal]

/-- trace of `ρ log ρ` -/
lemma trace_self_log {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) :
    (ρ * cfc Real.log ρ).trace =
      ∑ i, ((hρ.eigenvalues i * Real.log (hρ.eigenvalues i) : ℝ) : ℂ) := by
  have e1 := herm_conj_eq hρ
  rw [herm_cfc_eq hρ]
  have hU := unit_star_mul hρ.eigenvectorUnitary
  rw [show ρ * ((hρ.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun i => (Real.log (hρ.eigenvalues i) : ℂ)) *
      star (hρ.eigenvectorUnitary : Matrix ι ι ℂ)) =
      (hρ.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (fun i => (hρ.eigenvalues i : ℂ)) *
      star (hρ.eigenvectorUnitary : Matrix ι ι ℂ) *
      ((hρ.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun i => (Real.log (hρ.eigenvalues i) : ℂ)) *
      star (hρ.eigenvectorUnitary : Matrix ι ι ℂ)) by rw [← e1]]
  rw [trace_conj_self _ hU]
  push_cast; rfl

/-- trace of `ρ log σ` -/
lemma trace_cross_log {ρ σ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    (ρ * cfc Real.log σ).trace =
      ∑ i, ∑ j, ((hρ.eigenvalues i * Real.log (hσ.eigenvalues j) *
        Complex.normSq ((star (hρ.eigenvectorUnitary : Matrix ι ι ℂ) *
          (hσ.eigenvectorUnitary : Matrix ι ι ℂ)) i j) : ℝ) : ℂ) := by
  have e1 := herm_conj_eq hρ
  rw [herm_cfc_eq hσ]
  rw [show ρ * ((hσ.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun i => (Real.log (hσ.eigenvalues i) : ℂ)) *
      star (hσ.eigenvectorUnitary : Matrix ι ι ℂ)) =
      (hρ.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (fun i => (hρ.eigenvalues i : ℂ)) *
      star (hρ.eigenvectorUnitary : Matrix ι ι ℂ) *
      ((hσ.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun i => (Real.log (hσ.eigenvalues i) : ℂ)) *
      star (hσ.eigenvectorUnitary : Matrix ι ι ℂ)) by rw [← e1]]
  rw [trace_conj_conj]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [RCLike.star_def, Complex.mul_conj]
  push_cast; ring

end klein2

section klein3
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma supp_quad_zero {ρ σ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (hsupp : SuppLE ρ σ) (v : ι → ℂ) (hv : σ *ᵥ v = 0) : star v ⬝ᵥ (ρ *ᵥ v) = 0 := by
  have hmem : ρ *ᵥ v ∈ LinearMap.range σ.mulVecLin :=
    hsupp (LinearMap.mem_range.mpr ⟨v, rfl⟩)
  obtain ⟨u, hu⟩ := LinearMap.mem_range.mp hmem
  rw [Matrix.mulVecLin_apply] at hu
  rw [← hu, dotProduct_mulVec]
  have : star v ᵥ* σ = 0 := by
    have h1 := star_mulVec σ v
    rw [hσ.eq, hv, star_zero] at h1
    exact h1.symm
  rw [this, zero_dotProduct]

lemma unit_row_sum (W : Matrix ι ι ℂ) (hW : W * star W = 1) (i : ι) :
    ∑ j, Complex.normSq (W i j) = 1 := by
  have h := congrFun (congrFun hW i) i
  rw [mul_apply, one_apply_eq] at h
  have h2 : ∑ j, ((Complex.normSq (W i j) : ℝ) : ℂ) = 1 := by
    rw [← h]; refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [star_apply, RCLike.star_def, Complex.mul_conj]
  exact_mod_cast h2

lemma unit_col_sum (W : Matrix ι ι ℂ) (hW : star W * W = 1) (j : ι) :
    ∑ i, Complex.normSq (W i j) = 1 := by
  have h := congrFun (congrFun hW j) j
  rw [mul_apply, one_apply_eq] at h
  have h2 : ∑ i, ((Complex.normSq (W i j) : ℝ) : ℂ) = 1 := by
    rw [← h]; refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [star_apply, RCLike.star_def, mul_comm, Complex.mul_conj]
  exact_mod_cast h2

/-- Klein's inequality `Tr ρ log σ ≤ Tr ρ log ρ` for states with `supp ρ ⊆ supp σ`. -/
theorem klein {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hρt : ρ.trace = 1) (hσt : σ.trace = 1) (hsupp : SuppLE ρ σ) :
    (ρ * cfc Real.log σ).trace.re ≤ (ρ * cfc Real.log ρ).trace.re := by
  rw [trace_self_log hρ.1, trace_cross_log hρ.1 hσ.1]
  simp only [Complex.re_sum, Complex.ofReal_re]
  have hp0 : ∀ i, 0 ≤ hρ.1.eigenvalues i := hρ.eigenvalues_nonneg
  have hq0 : ∀ j, 0 ≤ hσ.1.eigenvalues j := hσ.eigenvalues_nonneg
  have hpsum : ∑ i, hρ.1.eigenvalues i = 1 := by
    have h := hρ.1.trace_eq_sum_eigenvalues
    rw [hρt] at h
    have h2 : ((∑ i, hρ.1.eigenvalues i : ℝ) : ℂ) = 1 := by push_cast; exact h.symm
    exact_mod_cast h2
  have hqsum : ∑ j, hσ.1.eigenvalues j = 1 := by
    have h := hσ.1.trace_eq_sum_eigenvalues
    rw [hσt] at h
    have h2 : ((∑ j, hσ.1.eigenvalues j : ℝ) : ℂ) = 1 := by push_cast; exact h.symm
    exact_mod_cast h2
  have hUu := unit_star_mul hρ.1.eigenvectorUnitary
  have hUu' := unit_mul_star hρ.1.eigenvectorUnitary
  have hVu := unit_star_mul hσ.1.eigenvectorUnitary
  have hVu' := unit_mul_star hσ.1.eigenvectorUnitary
  have eρ := herm_conj_eq hρ.1
  have eσ := herm_conj_eq hσ.1
  generalize (hρ.1.eigenvectorUnitary : Matrix ι ι ℂ) = U at hUu hUu' eρ ⊢
  generalize (hσ.1.eigenvectorUnitary : Matrix ι ι ℂ) = V at hVu hVu' eσ ⊢
  generalize hρ.1.eigenvalues = p at hp0 hpsum eρ ⊢
  generalize hσ.1.eigenvalues = q at hq0 hqsum eσ ⊢
  have hWW : (star U * V) * star (star U * V) = 1 := by
    rw [star_mul, star_star]
    calc star U * V * (star V * U) = star U * (V * star V) * U := by simp only [mul_assoc]
      _ = 1 := by rw [hVu', mul_one, hUu]
  have hWW' : star (star U * V) * (star U * V) = 1 := by
    rw [star_mul, star_star]
    calc star V * U * (star U * V) = star V * (U * star U) * V := by simp only [mul_assoc]
      _ = 1 := by rw [hUu', mul_one, hVu]
  generalize hW : star U * V = W at hWW hWW' ⊢
  have hrow := unit_row_sum W hWW
  have hcol := unit_col_sum W hWW'
  -- support: columns of `W` at zero eigenvalues of `σ`
  have hsup : ∀ j, q j = 0 → ∀ i, p i * Complex.normSq (W i j) = 0 := by
    intro j hqj
    have hv : σ *ᵥ (fun k => V k j) = 0 := by
      have h1 : σ * V = V * diagonal (fun i => (q i : ℂ)) := by
        rw [eσ]
        calc V * diagonal (fun i => (q i : ℂ)) * star V * V
            = V * diagonal (fun i => (q i : ℂ)) * (star V * V) := by simp only [mul_assoc]
          _ = _ := by rw [hVu, mul_one]
      funext k
      have h2 := congrFun (congrFun h1 k) j
      rw [mul_diagonal, hqj, mul_apply] at h2
      simp only [Complex.ofReal_zero, mul_zero] at h2
      simpa [mulVec, dotProduct] using h2
    have hq := supp_quad_zero hρ.1 hσ.1 hsupp _ hv
    have e2 : star V * ρ * V = star W * diagonal (fun i => (p i : ℂ)) * W := by
      rw [← hW, star_mul, star_star, eρ]; simp only [mul_assoc]
    have e3 : star (fun k => V k j) ⬝ᵥ (ρ *ᵥ (fun k => V k j)) = (star V * ρ * V) j j := by
      simp only [dotProduct, mulVec, mul_apply, star_apply, Pi.star_apply, Finset.mul_sum,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
    have e4 : (star W * diagonal (fun i => (p i : ℂ)) * W) j j =
        ∑ i, ((p i * Complex.normSq (W i j) : ℝ) : ℂ) := by
      rw [mul_apply]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [mul_diagonal, star_apply, RCLike.star_def]
      push_cast
      rw [Complex.normSq_eq_conj_mul_self]
      ring
    rw [e3, e2, e4] at hq
    have hq' : ∑ i, p i * Complex.normSq (W i j) = 0 := by exact_mod_cast hq
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hp0 i)
      (Complex.normSq_nonneg _))).mp hq' i (Finset.mem_univ _)
  have hterm : ∀ i j, Complex.normSq (W i j) * (p i - q j) ≤
      Complex.normSq (W i j) * (p i * Real.log (p i) - p i * Real.log (q j)) := by
    intro i j
    rcases (hq0 j).lt_or_eq with hqpos | hqz
    · exact mul_le_mul_of_nonneg_left (klein_scalar _ _ (hp0 i) hqpos) (Complex.normSq_nonneg _)
    · have h := hsup j hqz.symm i
      rw [← hqz]
      simp only [Real.log_zero, mul_zero, sub_zero]
      have e : Complex.normSq (W i j) * (p i * Real.log (p i)) =
          (p i * Complex.normSq (W i j)) * Real.log (p i) := by ring
      rw [e, h, zero_mul]
      linarith
  have e1 : ∑ i, ∑ j, Complex.normSq (W i j) * p i = 1 := by
    rw [← hpsum]; refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_mul, hrow i, one_mul]
  have e2 : ∑ i, ∑ j, Complex.normSq (W i j) * q j = 1 := by
    rw [Finset.sum_comm, ← hqsum]; refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Finset.sum_mul, hcol j, one_mul]
  have e3 : ∑ i, p i * Real.log (p i) =
      ∑ i, ∑ j, Complex.normSq (W i j) * (p i * Real.log (p i)) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_mul, hrow i, one_mul]
  have e4 : ∑ i, ∑ j, Complex.normSq (W i j) * (p i * Real.log (q j)) =
      ∑ i, ∑ j, p i * Real.log (q j) * Complex.normSq (W i j) := by
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  have hineq := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hterm i j))
  simp only [mul_sub, Finset.sum_sub_distrib] at hineq
  rw [e3]
  linarith

end klein3

lemma umegaki_nonneg (A : Pair) (hA : A.IsQ) : 0 ≤ umegaki A := by
  unfold umegaki
  apply div_nonneg _ (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  obtain ⟨⟨⟨hρ, hρt⟩, ⟨hσ, hσt⟩⟩, hsupp⟩ := hA
  have := klein hρ hσ hρt hσt hsupp
  linarith

lemma toPair_IsQ (X : CPair) (hX : X.IsFin) : X.toPair.IsQ := by
  obtain ⟨⟨hp0, hp1⟩, ⟨hq0, hq1⟩, hsupp⟩ := hX
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · show (diagonal (fun i => (X.p i : ℂ))).PosSemidef
    rw [posSemidef_diagonal_iff]
    intro i; exact_mod_cast hp0 i
  · show (diagonal (fun i => (X.p i : ℂ))).trace = 1
    rw [trace_diagonal]; exact_mod_cast hp1
  · show (diagonal (fun i => (X.q i : ℂ))).PosSemidef
    rw [posSemidef_diagonal_iff]
    intro i; exact_mod_cast hq0 i
  · show (diagonal (fun i => (X.q i : ℂ))).trace = 1
    rw [trace_diagonal]; exact_mod_cast hq1
  · show LinearMap.range (diagonal (fun i => (X.p i : ℂ))).mulVecLin ≤
      LinearMap.range (diagonal (fun i => (X.q i : ℂ))).mulVecLin
    rintro w ⟨u, rfl⟩
    refine ⟨fun i => if X.q i = 0 then 0 else (X.p i / X.q i : ℂ) * u i, ?_⟩
    funext i
    simp only [Matrix.mulVecLin_apply, mulVec_diagonal]
    by_cases hqi : X.q i = 0
    · simp [hqi, hsupp i hqi]
    · rw [if_neg hqi]
      have : (X.q i : ℂ) ≠ 0 := by exact_mod_cast hqi
      field_simp

lemma binary_IsFin (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) : (CPair.binary t).IsFin := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i; fin_cases i <;> simp [CPair.binary]
  · show ∑ i : Fin 2, (![1, 0] : Fin 2 → ℝ) i = 1
    simp [Fin.sum_univ_two]
  · intro i; fin_cases i <;> simp [CPair.binary] <;> linarith
  · show ∑ i : Fin 2, (![t, 1 - t] : Fin 2 → ℝ) i = 1
    simp [Fin.sum_univ_two]
  · intro i hi; fin_cases i
    · simp [CPair.binary] at hi; linarith
    · simp [CPair.binary]

end T7

open T7

theorem solution (D : Pair → ℝ) (hnorm : D unitPair = 0) (hcont : LorenzCont (restr D))
    (hexp : ExpansibleUnif (restr D)) (hcat : IsCatMono D) :
    ∀ A : Pair, A.IsQ → D A = umegaki A := by
  -- classical Lorenz monotonicity of the restriction (catalytic ⇒ QLD, eq. (25))
  have hQLD := (CatalyticLorenzRE.eq_25.2.2 D hcat).1
  have hmono : ClassLorenzMono (restr D) := fun X Y hX hY hXY =>
    hQLD X.toPair Y.toPair (toPair_IsQ X hX) (toPair_IsQ Y hY) hXY
  have hnorm' : restr D CPair.one = 0 := hnorm
  -- Lemma 14: `𝔻(X_t) = -log₂ t`
  have hbin := (CatalyticLorenzRE.lemma_14 (restr D) hmono hnorm').1.mp hexp
  -- eq. (31): `𝔻 = g ∘ D`
  obtain ⟨g, -, -, hrep⟩ := (CatalyticLorenzRE.eq_31).1 D hcont hcat
  -- `g` is the identity on `[0, ∞)`
  have hg : ∀ r : ℝ, 0 ≤ r → g r = r := by
    intro r hr
    set t : ℝ := (2 : ℝ) ^ (-r) with ht
    have ht0 : 0 < t := Real.rpow_pos_of_pos (by norm_num) _
    have ht1 : t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    have hlog : -Real.logb 2 t = r := by
      rw [ht, Real.logb_rpow (by norm_num) (by norm_num)]; ring
    have h1 := hrep (CPair.binary t).toPair (toPair_IsQ _ (binary_IsFin t ht0 ht1))
    rw [umegaki_binary, hlog] at h1
    rw [← h1]
    exact (hbin t ht0 ht1).trans hlog
  intro A hA
  rw [hrep A hA, hg _ (umegaki_nonneg A hA)]
