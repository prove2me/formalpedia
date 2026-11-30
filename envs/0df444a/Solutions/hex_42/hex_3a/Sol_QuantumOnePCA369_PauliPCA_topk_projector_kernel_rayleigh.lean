-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.topk_projector_kernel_rayleigh
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:42:37.560842+00:00
-- url     : https://prove2.me/submissions/897f1b55-69f1-4281-93c5-e6b5741928ad

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
open Matrix
namespace QuantumOnePCA369.PauliPCA.TKaux
open Module InnerProductSpace
section Abstract
variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {T S : E →ₗ[𝕜] E} {m : ℕ}
lemma re_inner_apply_eq_sum (hT : T.IsSymmetric) (hn : finrank 𝕜 E = m) (x : E) :
    RCLike.re (inner 𝕜 (T x) x) =
      ∑ k, hT.eigenvalues hn k * ‖inner 𝕜 (hT.eigenvectorBasis hn k) (x)‖ ^ 2 := by
  set b := hT.eigenvectorBasis hn
  have h : inner 𝕜 (T x) (x) = ∑ k, (hT.eigenvalues hn k : 𝕜) * ((‖inner 𝕜 (b k) (x)‖ ^ 2 : ℝ) : 𝕜) := by
    rw [← b.sum_inner_mul_inner (T x) x]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hT (x) (b k), hT.apply_eigenvectorBasis hn k, inner_smul_right, mul_assoc]
    congr 1
    rw [← inner_conj_symm, RCLike.conj_mul]
    norm_cast
  rw [h, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← RCLike.ofReal_mul, RCLike.ofReal_re]
lemma inner_eigenvectorBasis_eq_zero_of_mem_span (hT : T.IsSymmetric) (hn : finrank 𝕜 E = m)
    {K : Set (Fin m)} {x : E} (hx : x ∈ Submodule.span 𝕜 (hT.eigenvectorBasis hn '' K))
    {k : Fin m} (hk : k ∉ K) : inner 𝕜 (hT.eigenvectorBasis hn k) (x) = 0 := by
  set b := hT.eigenvectorBasis hn
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i, hi, rfl⟩
    have hki : k ≠ i := fun h => hk (h ▸ hi)
    exact b.orthonormal.2 hki
  · simp
  · intro u v _ _ hu hv; rw [inner_add_right, hu, hv, add_zero]
  · intro c u _ hu; rw [inner_smul_right, hu, mul_zero]
lemma finrank_span_eigenvectorBasis (hT : T.IsSymmetric) (hn : finrank 𝕜 E = m)
    (K : Finset (Fin m)) :
    finrank 𝕜 (Submodule.span 𝕜 (hT.eigenvectorBasis hn '' (K : Set (Fin m)))) = K.card := by
  set b := hT.eigenvectorBasis hn
  have hli : LinearIndependent 𝕜 (fun i : (K : Set (Fin m)) => b i) :=
    b.orthonormal.linearIndependent.comp _ Subtype.val_injective
  have hr : Set.range (fun i : (K : Set (Fin m)) => b i) = b '' (K : Set (Fin m)) := by
    ext y; simp
  rw [← hr, finrank_span_eq_card hli]
  simp
theorem minmax_abstract (hT : T.IsSymmetric) (hn : finrank 𝕜 E = m) (j : Fin m) :
    (∀ V : Submodule 𝕜 E, (j : ℕ) + 1 ≤ finrank 𝕜 V →
      ∃ x ∈ V, x ≠ 0 ∧ RCLike.re (inner 𝕜 (T x) x) ≤ hT.eigenvalues hn j * ‖x‖ ^ 2) ∧
    (∃ V : Submodule 𝕜 E, finrank 𝕜 V = (j : ℕ) + 1 ∧
      ∀ x ∈ V, hT.eigenvalues hn j * ‖x‖ ^ 2 ≤ RCLike.re (inner 𝕜 (T x) x)) := by
  constructor
  · intro V hV
    set R := Submodule.span 𝕜 (hT.eigenvectorBasis hn '' ((Finset.Ici j : Finset (Fin m)) : Set (Fin m)))
    have hVR : V ⊓ R ≠ ⊥ := by
      intro hbot
      have hdim := Submodule.finrank_sup_add_finrank_inf_eq V R
      rw [hbot, finrank_bot, add_zero, finrank_span_eigenvectorBasis hT hn, Fin.card_Ici] at hdim
      have hle : finrank 𝕜 ↥(V ⊔ R) ≤ m := hn ▸ Submodule.finrank_le _
      have hj := j.isLt
      omega
    obtain ⟨x, ⟨hxV, hxR⟩, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVR
    refine ⟨x, hxV, hx0, ?_⟩
    rw [re_inner_apply_eq_sum hT hn, ← (hT.eigenvectorBasis hn).sum_sq_norm_inner_right x, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : j ≤ k
    · exact mul_le_mul_of_nonneg_right (hT.eigenvalues_antitone hn hk) (by positivity)
    · have : inner 𝕜 (hT.eigenvectorBasis hn k) (x) = 0 :=
        inner_eigenvectorBasis_eq_zero_of_mem_span hT hn hxR (by simpa using hk)
      simp [this]
  · refine ⟨Submodule.span 𝕜 (hT.eigenvectorBasis hn '' ((Finset.Iic j : Finset (Fin m)) : Set (Fin m))),
      ?_, fun x hxP => ?_⟩
    · rw [finrank_span_eigenvectorBasis hT hn, Fin.card_Iic]
    rw [re_inner_apply_eq_sum hT hn, ← (hT.eigenvectorBasis hn).sum_sq_norm_inner_right x, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : k ≤ j
    · exact mul_le_mul_of_nonneg_right (hT.eigenvalues_antitone hn hk) (by positivity)
    · have : inner 𝕜 (hT.eigenvectorBasis hn k) (x) = 0 :=
        inner_eigenvectorBasis_eq_zero_of_mem_span hT hn hxP (by simpa using hk)
      simp [this]
end Abstract
section MatrixForm
variable {n : Type} [Fintype n] [DecidableEq n]
lemma quad_eq (M : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    RCLike.re (inner ℂ (Matrix.toEuclideanLin M x) x) =
      (star (WithLp.ofLp x) ⬝ᵥ (M *ᵥ WithLp.ofLp x)).re := by
  rw [← inner_conj_symm, RCLike.conj_re, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl
omit [DecidableEq n] in
lemma norm_sq_eq (x : EuclideanSpace ℂ n) :
    ‖x‖ ^ 2 = (star (WithLp.ofLp x) ⬝ᵥ WithLp.ofLp x).re := by
  rw [@norm_sq_eq_re_inner ℂ, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl
theorem minmax_matrix (A : Matrix n n ℂ) (hA : A.IsHermitian) (j : Fin (Fintype.card n)) :
    (∀ V : Submodule ℂ (n → ℂ), (j : ℕ) + 1 ≤ finrank ℂ V →
      ∃ x ∈ V, x ≠ 0 ∧ (star x ⬝ᵥ (A *ᵥ x)).re ≤ hA.eigenvalues₀ j * (star x ⬝ᵥ x).re) ∧
    (∃ V : Submodule ℂ (n → ℂ), finrank ℂ V = (j : ℕ) + 1 ∧
      ∀ x ∈ V, hA.eigenvalues₀ j * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ (A *ᵥ x)).re) := by
  set e : EuclideanSpace ℂ n ≃ₗ[ℂ] (n → ℂ) := WithLp.linearEquiv 2 ℂ (n → ℂ)
  have he : ∀ x, e x = WithLp.ofLp x := fun _ => rfl
  obtain ⟨h1, h2⟩ := minmax_abstract (T := Matrix.toEuclideanLin A)
    (Matrix.isSymmetric_toEuclideanLin_iff.2 hA) finrank_euclideanSpace j
  constructor
  · intro V hV
    obtain ⟨x, hxV, hx0, hx⟩ := h1 (V.map e.symm.toLinearMap) (by rw [LinearEquiv.finrank_map_eq]; exact hV)
    refine ⟨e x, ?_, ?_, ?_⟩
    · obtain ⟨y, hy, rfl⟩ := hxV; simpa using hy
    · simpa using hx0
    · rw [he, ← quad_eq, ← norm_sq_eq]; exact hx
  · obtain ⟨W, hW, hWx⟩ := h2
    refine ⟨W.map e.toLinearMap, by rw [LinearEquiv.finrank_map_eq]; exact hW, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have := hWx y hy
    show hA.eigenvalues₀ j * (star (WithLp.ofLp y) ⬝ᵥ WithLp.ofLp y).re ≤
      (star (WithLp.ofLp y) ⬝ᵥ (A *ᵥ WithLp.ofLp y)).re
    rw [← quad_eq, ← norm_sq_eq]; exact this
end MatrixForm
section Spectral
open QuantumOnePCA369.PauliPCA
variable {ι : Type} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι] in
lemma braket_eq (a b : ι → ℂ) : braket a b = star a ⬝ᵥ b := by
  simp [braket, dotProduct]
omit [DecidableEq ι] in
lemma normSq2_eq (v : ι → ℂ) : normSq2 v = (star v ⬝ᵥ v).re := by
  simp [normSq2, dotProduct, Complex.re_sum, Complex.normSq_apply, Complex.mul_re]
omit [DecidableEq ι] in
lemma N_pos {v : ι → ℂ} (hv : v ≠ 0) : 0 < (star v ⬝ᵥ v).re := by
  rw [← normSq2_eq]
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h; push Not at h; exact hv (funext h)
  exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.2 hi⟩
omit [DecidableEq ι] in
lemma N_nonneg (v : ι → ℂ) : 0 ≤ (star v ⬝ᵥ v).re := by
  rw [← normSq2_eq]; exact Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
omit [DecidableEq ι] in
lemma quad_scale (M : Matrix ι ι ℂ) (t : ℝ) (v : ι → ℂ) :
    (star ((t : ℂ) • v) ⬝ᵥ (M *ᵥ ((t : ℂ) • v))).re = t * t * (star v ⬝ᵥ (M *ᵥ v)).re := by
  rw [star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul]
  simp [Complex.conj_ofReal, smul_eq_mul, Complex.mul_re]
  ring
omit [DecidableEq ι] in
lemma norm_scale (t : ℝ) (v : ι → ℂ) :
    (star ((t : ℂ) • v) ⬝ᵥ ((t : ℂ) • v)).re = t * t * (star v ⬝ᵥ v).re := by
  rw [star_smul, smul_dotProduct, dotProduct_smul]
  simp [Complex.conj_ofReal, smul_eq_mul, Complex.mul_re]
  ring
lemma topk_compare {A P : Matrix ι ι ℂ} {k : ℕ} (hP : IsTopKProj A P k) (u w : ι → ℂ)
    (hu : P *ᵥ u = u) (hw : P *ᵥ w = 0) :
    (star w ⬝ᵥ (A *ᵥ w)).re * (star u ⬝ᵥ u).re ≤ (star u ⬝ᵥ (A *ᵥ u)).re * (star w ⬝ᵥ w).re := by
  by_cases hu0 : u = 0
  · subst hu0; simp
  by_cases hw0 : w = 0
  · subst hw0; simp
  have hNu := N_pos hu0
  have hNw := N_pos hw0
  set su := Real.sqrt (star u ⬝ᵥ u).re
  set sw := Real.sqrt (star w ⬝ᵥ w).re
  have hsu : 0 < su := Real.sqrt_pos.2 hNu
  have hsw : 0 < sw := Real.sqrt_pos.2 hNw
  have hsu2 : su * su = (star u ⬝ᵥ u).re := Real.mul_self_sqrt hNu.le
  have hsw2 : sw * sw = (star w ⬝ᵥ w).re := Real.mul_self_sqrt hNw.le
  have h := hP.2.2.2 (((su⁻¹ : ℝ) : ℂ) • u) (((sw⁻¹ : ℝ) : ℂ) • w)
    (by rw [mulVec_smul, hu]) (by rw [mulVec_smul, hw, smul_zero])
    (by rw [normSq2_eq, norm_scale, ← hsu2]; field_simp)
    (by rw [normSq2_eq, norm_scale, ← hsw2]; field_simp)
  rw [braket_eq, braket_eq, quad_scale, quad_scale] at h
  rw [← hsu2, ← hsw2]
  have hsu' : 0 < su⁻¹ * su⁻¹ := by positivity
  have hsw' : 0 < sw⁻¹ * sw⁻¹ := by positivity
  have e1 : su⁻¹ * su⁻¹ * (su * su) = 1 := by field_simp
  have e2 : sw⁻¹ * sw⁻¹ * (sw * sw) = 1 := by field_simp
  have := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ (su * su) * (sw * sw))
  have L : sw⁻¹ * sw⁻¹ * (star w ⬝ᵥ (A *ᵥ w)).re * (su * su * (sw * sw)) =
      (star w ⬝ᵥ (A *ᵥ w)).re * (su * su) := by field_simp
  have R : su⁻¹ * su⁻¹ * (star u ⬝ᵥ (A *ᵥ u)).re * (su * su * (sw * sw)) =
      (star u ⬝ᵥ (A *ᵥ u)).re * (sw * sw) := by field_simp
  linarith
theorem topk_kernel_rayleigh (A P : Matrix ι ι ℂ) (hA : A.IsHermitian) (k : ℕ)
    (hk : k < Fintype.card ι) (hP : IsTopKProj A P k) (w : ι → ℂ) (hw : P *ᵥ w = 0) :
    (braket w (A *ᵥ w)).re ≤ hA.eigenvalues₀ ⟨k, hk⟩ * normSq2 w := by
  rw [braket_eq, normSq2_eq]
  by_contra hlt
  rw [not_le] at hlt
  have hw0 : w ≠ 0 := by
    rintro rfl; simp at hlt
  obtain ⟨⟨hPP, hPh⟩, hrank, hcomm, hcmpP⟩ := hP
  set R := LinearMap.range P.mulVecLin
  have hR : ∀ a ∈ R, P *ᵥ a = a := by
    rintro _ ⟨y, rfl⟩
    simp only [mulVecLin_apply, mulVec_mulVec, hPP]
  have hRdim : Module.finrank ℂ R = k := hrank
  have hinf : R ⊓ Submodule.span ℂ {w} = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro x ⟨hxR, hxw⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hxw
    have := hR _ hxR
    rw [mulVec_smul, hw, smul_zero] at this
    exact this.symm
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq R (Submodule.span ℂ {w})
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hw0, hRdim] at hdim
  obtain ⟨h1, -⟩ := minmax_matrix A hA ⟨k, hk⟩
  obtain ⟨x, hxV, hx0, hx⟩ := h1 (R ⊔ Submodule.span ℂ {w}) (by simp only; omega)
  obtain ⟨a, haR, b, hb, rfl⟩ := Submodule.mem_sup.1 hxV
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
  have hPa := hR a haR
  have hstarP : ∀ v : ι → ℂ, star v ᵥ* P = star (P *ᵥ v) := by
    intro v; rw [star_mulVec, hPh]
  have hAw : P *ᵥ (A *ᵥ w) = 0 := by rw [mulVec_mulVec, hcomm, ← mulVec_mulVec, hw, mulVec_zero]
  have c1 : star a ⬝ᵥ (A *ᵥ w) = 0 := by
    rw [← hPa, star_mulVec, hPh, ← dotProduct_mulVec, hAw, dotProduct_zero]
  have c2 : star w ⬝ᵥ (A *ᵥ a) = 0 := by
    rw [← hPa, mulVec_mulVec, ← hcomm, ← mulVec_mulVec, dotProduct_mulVec, hstarP, hw, star_zero,
      zero_dotProduct]
  have c3 : star a ⬝ᵥ w = 0 := by
    rw [← hPa, star_mulVec, hPh, ← dotProduct_mulVec, hw, dotProduct_zero]
  have c4 : star w ⬝ᵥ a = 0 := by
    rw [← hPa, dotProduct_mulVec, hstarP, hw, star_zero, zero_dotProduct]
  have hQ : (star (a + c • w) ⬝ᵥ (A *ᵥ (a + c • w))).re =
      (star a ⬝ᵥ (A *ᵥ a)).re + Complex.normSq c * (star w ⬝ᵥ (A *ᵥ w)).re := by
    rw [star_add, star_smul, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, c1, c2]
    simp [smul_eq_mul, Complex.mul_re, Complex.normSq_apply]
    ring
  have hN : (star (a + c • w) ⬝ᵥ (a + c • w)).re =
      (star a ⬝ᵥ a).re + Complex.normSq c * (star w ⬝ᵥ w).re := by
    rw [star_add, star_smul, add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, c3, c4]
    simp [smul_eq_mul, Complex.mul_re, Complex.normSq_apply]
    ring
  have hcmp := topk_compare ⟨⟨hPP, hPh⟩, hrank, hcomm, hcmpP⟩ a w hPa hw
  have hNx := N_pos hx0
  have hNw := N_pos hw0
  rw [hQ, hN] at hx
  rw [hN] at hNx
  set Qa := (star a ⬝ᵥ (A *ᵥ a)).re
  set Qw := (star w ⬝ᵥ (A *ᵥ w)).re
  set Na := (star a ⬝ᵥ a).re
  set Nw := (star w ⬝ᵥ w).re
  set s := Complex.normSq c
  set l := hA.eigenvalues₀ ⟨k, hk⟩
  have p1 : Qw * (Na + s * Nw) ≤ Nw * (Qa + s * Qw) := by nlinarith
  have p2 : l * Nw * (Na + s * Nw) < Qw * (Na + s * Nw) := mul_lt_mul_of_pos_right hlt hNx
  have p3 : Nw * (Qa + s * Qw) ≤ Nw * (l * (Na + s * Nw)) := mul_le_mul_of_nonneg_left hx hNw.le
  nlinarith
end Spectral
end QuantumOnePCA369.PauliPCA.TKaux
open Matrix QuantumOnePCA369.PauliPCA in
theorem solution :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (A P : Matrix ι ι ℂ) (hA : A.IsHermitian) (k : ℕ) (hk : k < Fintype.card ι), IsTopKProj A P k → ∀ w : ι → ℂ, P *ᵥ w = 0 → (braket w (A *ᵥ w)).re ≤ hA.eigenvalues₀ ⟨k, hk⟩ * normSq2 w := by
  intro ι _ _ A P hA k hk hP w hw
  exact QuantumOnePCA369.PauliPCA.TKaux.topk_kernel_rayleigh A P hA k hk hP w hw
