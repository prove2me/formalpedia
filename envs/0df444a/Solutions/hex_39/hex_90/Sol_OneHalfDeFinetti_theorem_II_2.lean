-- Prove2me | solution 1 for OneHalfDeFinetti.theorem_II_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:28:53.926918+00:00
-- url     : https://prove2.me/submissions/f32a3d5b-3c5a-48ff-bf9d-19fa70c327ee

import Mathlib
import Definitions.hex_f9.hex_db.Def_ArgmaxDeFinetti_vnorm
import Definitions.hex_28.hex_83.Def_OneHalfDeFinetti_Symmetry
import Definitions.hex_ef.hex_06.Def_OneHalfDeFinetti_Coherent

set_option autoImplicit false

open Matrix ArgmaxDeFinetti.Supplement
open scoped Kronecker ComplexConjugate

open OneHalfDeFinetti

namespace P2M_39900f60

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false


lemma isCompact_convexHull_of_isCompact {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsCompact K) : IsCompact (convexHull ℝ K) := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | ⟨k0, hk0⟩
  · simp
  set N := Module.finrank ℝ E + 1 with hN
  let f : (Fin N → ℝ) × (Fin N → E) → E := fun p => ∑ i, p.1 i • p.2 i
  have hf : Continuous f := by
    apply continuous_finsetSum
    intro i _
    exact ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)
  have hS : IsCompact (stdSimplex ℝ (Fin N) ×ˢ Set.pi Set.univ (fun _ : Fin N => K)) :=
    (isCompact_stdSimplex ℝ (Fin N)).prod (isCompact_univ_pi (fun _ => hK))
  have heq : convexHull ℝ K = f '' (stdSimplex ℝ (Fin N) ×ˢ Set.pi Set.univ (fun _ => K)) := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨ι, _, z, w, hzK, hai, hw0, hw1, hx⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have hcard : Fintype.card ι ≤ N := by
        have h1 := hai.card_le_finrank_succ
        have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ Module.finrank ℝ E :=
          Submodule.finrank_le _
        omega
      obtain ⟨e⟩ : Nonempty (ι ↪ Fin N) :=
        Function.Embedding.nonempty_of_card_le (by simpa using hcard)
      have hsum : ∀ (F : Fin N → E), (∀ j, j ∉ Set.range e → F j = 0) →
          ∑ j, F j = ∑ i, F (e i) := by
        intro F hF
        rw [← Finset.sum_map Finset.univ e F]
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        apply hF
        rintro ⟨i, rfl⟩
        exact hj (Finset.mem_map_of_mem _ (Finset.mem_univ i))
      have hsumR : ∀ (F : Fin N → ℝ), (∀ j, j ∉ Set.range e → F j = 0) →
          ∑ j, F j = ∑ i, F (e i) := by
        intro F hF
        rw [← Finset.sum_map Finset.univ e F]
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        apply hF
        rintro ⟨i, rfl⟩
        exact hj (Finset.mem_map_of_mem _ (Finset.mem_univ i))
      have hext : ∀ j, j ∉ Set.range e → Function.extend e w 0 j = 0 := by
        intro j hj
        rw [Function.extend_apply' _ _ _ (by simpa using hj)]
        rfl
      refine ⟨(Function.extend e w 0, Function.extend e z (fun _ => k0)), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · intro j
        dsimp only
        by_cases hj : j ∈ Set.range e
        · obtain ⟨i, rfl⟩ := hj
          rw [e.injective.extend_apply]
          exact (hw0 i).le
        · rw [hext j hj]
      · dsimp only
        rw [hsumR _ hext]
        simp only [e.injective.extend_apply]
        exact hw1
      · intro j _
        dsimp only
        by_cases hj : j ∈ Set.range e
        · obtain ⟨i, rfl⟩ := hj
          simp only [e.injective.extend_apply]
          exact hzK ⟨i, rfl⟩
        · rw [Function.extend_apply' _ _ _ (by simpa using hj)]
          exact hk0
      · show ∑ j, Function.extend e w 0 j • Function.extend e z (fun _ => k0) j = x
        rw [hsum]
        · simp only [e.injective.extend_apply]
          exact hx
        · intro j hj
          rw [hext j hj, zero_smul]
    · rintro _ ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
      exact Convex.sum_mem (convex_convexHull ℝ K) (fun i _ => hw.1 i) hw.2
        (fun i _ => subset_convexHull ℝ K (hz i (Set.mem_univ _)))
  rw [heq]
  exact hS.image hf





lemma isCompact_unitary (d : ℕ) :
    IsCompact (unitary (Matrix (Fin d) (Fin d) ℂ) : Set (Matrix (Fin d) (Fin d) ℂ)) := by
  have hclosed : IsClosed (unitary (Matrix (Fin d) (Fin d) ℂ) : Set (Matrix (Fin d) (Fin d) ℂ)) := by
    have : (unitary (Matrix (Fin d) (Fin d) ℂ) : Set (Matrix (Fin d) (Fin d) ℂ)) =
        (fun M : Matrix (Fin d) (Fin d) ℂ => star M * M) ⁻¹' {1} ∩
          (fun M : Matrix (Fin d) (Fin d) ℂ => M * star M) ⁻¹' {1} := by
      ext M
      exact Iff.rfl
    rw [this]
    exact (isClosed_singleton.preimage (continuous_star.mul continuous_id)).inter
      (isClosed_singleton.preimage (continuous_id.mul continuous_star))
  have hsub : (unitary (Matrix (Fin d) (Fin d) ℂ) : Set (Matrix (Fin d) (Fin d) ℂ)) ⊆
      Set.pi Set.univ (fun _ : Fin d => Set.pi Set.univ (fun _ : Fin d => Metric.closedBall (0:ℂ) 1)) := by
    intro M hM i _ j _
    have h : (star M * M) j j = (1 : Matrix (Fin d) (Fin d) ℂ) j j := by
      rw [Unitary.star_mul_self_of_mem hM]
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
    have h2 : ∑ k, ‖M k j‖ ^ 2 = 1 := by
      have h3 : ∑ k, (star (M k j) * M k j) = ((∑ k, ‖M k j‖ ^ 2 : ℝ) : ℂ) := by
        push_cast
        apply Finset.sum_congr rfl
        intro k _
        rw [Complex.star_def, Complex.conj_mul']
      rw [h3] at h
      exact_mod_cast h
    have h4 : ‖M i j‖ ^ 2 ≤ 1 := by
      rw [← h2]
      exact Finset.single_le_sum (f := fun k => ‖M k j‖ ^ 2) (fun k _ => by positivity)
        (Finset.mem_univ i)
    rw [mem_closedBall_zero_iff]
    nlinarith [norm_nonneg (M i j)]
  exact (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1).of_isClosed_subset
    hclosed hsub

instance (d : ℕ) : CompactSpace (Matrix.unitaryGroup (Fin d) ℂ) :=
  isCompact_iff_compactSpace.mp (isCompact_unitary d)

/-- squared Frobenius norm -/
noncomputable def fro {n : Type} [Fintype n] (X : Matrix n n ℂ) : ℝ := ∑ i, ∑ j, ‖X i j‖ ^ 2

lemma fro_nonneg {n : Type} [Fintype n] (X : Matrix n n ℂ) : 0 ≤ fro X := by
  unfold fro; positivity

lemma continuous_fro {n : Type} [Fintype n] : Continuous (fro : Matrix n n ℂ → ℝ) := by
  unfold fro
  apply continuous_finsetSum; intro i _
  apply continuous_finsetSum; intro j _
  exact ((continuous_norm.comp ((continuous_apply j).comp (continuous_apply i)))).pow 2

lemma fro_eq_zero {n : Type} [Fintype n] (X : Matrix n n ℂ) (h : fro X = 0) : X = 0 := by
  unfold fro at h
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)] at h
  ext i j
  have h1 := h i (Finset.mem_univ i)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)] at h1
  have h2 := h1 j (Finset.mem_univ j)
  simpa using h2

lemma fro_mid {n : Type} [Fintype n] (X Y : Matrix n n ℂ) :
    fro ((1/2 : ℝ) • X + (1/2 : ℝ) • Y) = (1/2) * fro X + (1/2) * fro Y - (1/4) * fro (X - Y) := by
  unfold fro
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Complex.sq_norm,
    Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
    Complex.sub_re, Complex.sub_im, smul_eq_mul]
  ring

lemma fro_eq_trace {n : Type} [Fintype n] (X : Matrix n n ℂ) : fro X = (trace (Xᴴ * X)).re := by
  unfold fro
  simp only [trace, diag, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

lemma fro_conj {n : Type} [Fintype n] [DecidableEq n] (U X : Matrix n n ℂ) (hU : Uᴴ * U = 1) :
    fro (U * X * Uᴴ) = fro X := by
  rw [fro_eq_trace, fro_eq_trace]
  congr 1
  have : (U * X * Uᴴ)ᴴ * (U * X * Uᴴ) = U * (Xᴴ * X) * Uᴴ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
  rw [this, trace_mul_cycle, hU, Matrix.one_mul]

section fixed

variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

noncomputable def Nf (Z : Matrix n n ℂ × Matrix m m ℂ) : ℝ := fro Z.1 + fro Z.2

/-- conjugation as a real-linear map -/
def conjL (U : Matrix n n ℂ) (V : Matrix m m ℂ) :
    (Matrix n n ℂ × Matrix m m ℂ) →ₗ[ℝ] (Matrix n n ℂ × Matrix m m ℂ) where
  toFun Z := (U * Z.1 * Uᴴ, V * Z.2 * Vᴴ)
  map_add' := by
    intro Z Z'
    simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' := by
    intro r Z
    simp

lemma Nf_nonneg (Z : Matrix n n ℂ × Matrix m m ℂ) : 0 ≤ Nf Z :=
  add_nonneg (fro_nonneg _) (fro_nonneg _)

lemma continuous_Nf : Continuous (Nf : Matrix n n ℂ × Matrix m m ℂ → ℝ) :=
  (continuous_fro.comp continuous_fst).add (continuous_fro.comp continuous_snd)

lemma Nf_mid (Z Z' : Matrix n n ℂ × Matrix m m ℂ) :
    Nf ((1/2:ℝ) • Z + (1/2:ℝ) • Z') = (1/2) * Nf Z + (1/2) * Nf Z' - (1/4) * Nf (Z - Z') := by
  unfold Nf
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub]
  rw [fro_mid, fro_mid]; ring

lemma Nf_eq_zero (Z : Matrix n n ℂ × Matrix m m ℂ) (h : Nf Z = 0) : Z = 0 := by
  unfold Nf at h
  have h1 := fro_nonneg Z.1
  have h2 := fro_nonneg Z.2
  have e1 : fro Z.1 = 0 := by linarith
  have e2 : fro Z.2 = 0 := by linarith
  exact Prod.ext (fro_eq_zero _ e1) (fro_eq_zero _ e2)

lemma Nf_conj (U : Matrix n n ℂ) (V : Matrix m m ℂ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (Z : Matrix n n ℂ × Matrix m m ℂ) : Nf (conjL U V Z) = Nf Z := by
  unfold Nf
  simp only [conjL, LinearMap.coe_mk, AddHom.coe_mk]
  rw [fro_conj _ _ hU, fro_conj _ _ hV]

lemma exists_fixed (K : Set (Matrix n n ℂ × Matrix m m ℂ)) (hK : IsCompact K) (hne : K.Nonempty)
    (S : Set (Matrix n n ℂ × Matrix m m ℂ))
    (hS : ∀ UV ∈ S, UV.1ᴴ * UV.1 = 1 ∧ UV.2ᴴ * UV.2 = 1)
    (hSK : ∀ UV ∈ S, ∀ Z ∈ K, conjL UV.1 UV.2 Z ∈ K) :
    ∃ Z0 ∈ convexHull ℝ K, ∀ UV ∈ S, conjL UV.1 UV.2 Z0 = Z0 := by
  have hH : IsCompact (convexHull ℝ K) := isCompact_convexHull_of_isCompact hK
  have hHne : (convexHull ℝ K).Nonempty := hne.convexHull
  obtain ⟨Z0, hZ0, hmin⟩ := hH.exists_isMinOn hHne continuous_Nf.continuousOn
  rw [isMinOn_iff] at hmin
  refine ⟨Z0, hZ0, ?_⟩
  intro UV hUV
  set Z1 := conjL UV.1 UV.2 Z0 with hZ1def
  have hZ1 : Z1 ∈ convexHull ℝ K := by
    have : conjL UV.1 UV.2 '' convexHull ℝ K ⊆ convexHull ℝ K := by
      rw [LinearMap.image_convexHull]
      apply convexHull_min _ (convex_convexHull ℝ K)
      rintro _ ⟨Z, hZ, rfl⟩
      exact subset_convexHull ℝ K (hSK UV hUV Z hZ)
    exact this ⟨Z0, hZ0, rfl⟩
  have hN1 : Nf Z1 = Nf Z0 := Nf_conj _ _ (hS UV hUV).1 (hS UV hUV).2 Z0
  have hmid : (1/2:ℝ) • Z0 + (1/2:ℝ) • Z1 ∈ convexHull ℝ K :=
    convex_convexHull ℝ K hZ0 hZ1 (by norm_num) (by norm_num) (by norm_num)
  have h1 : Nf Z0 ≤ Nf ((1/2:ℝ) • Z0 + (1/2:ℝ) • Z1) := hmin _ hmid
  rw [Nf_mid, hN1] at h1
  have h2 : Nf (Z0 - Z1) = 0 := le_antisymm (by linarith) (Nf_nonneg _)
  have := Nf_eq_zero _ h2
  exact (sub_eq_zero.mp this).symm

end fixed



lemma schur_eigen {n α : Type} [Fintype n] [DecidableEq n] (W : Submodule ℂ (n → ℂ))
    (hW0 : W ≠ ⊥) (U : α → Matrix n n ℂ) (hWinv : ∀ g, ∀ v ∈ W, U g *ᵥ v ∈ W)
    (hirr : ∀ S : Submodule ℂ (n → ℂ), S ≤ W → (∀ g, ∀ v ∈ S, U g *ᵥ v ∈ S) → S = ⊥ ∨ S = W)
    (X : Matrix n n ℂ) (hXW : ∀ v ∈ W, X *ᵥ v ∈ W) (hcomm : ∀ g, U g * X = X * U g) :
    ∃ l : ℂ, ∀ v ∈ W, X *ᵥ v = l • v := by
  have hXW' : ∀ v ∈ W, Matrix.toLin' X v ∈ W := by
    intro v hv
    rw [Matrix.toLin'_apply]
    exact hXW v hv
  let f : W →ₗ[ℂ] W := (Matrix.toLin' X).restrict hXW'
  haveI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW0
  obtain ⟨l, hl⟩ := Module.End.exists_eigenvalue f
  obtain ⟨v, hv⟩ := hl.exists_hasEigenvector
  refine ⟨l, ?_⟩
  set S : Submodule ℂ (n → ℂ) := W ⊓ Module.End.eigenspace (Matrix.toLin' X) l with hS
  have hmemS : ∀ x, x ∈ S ↔ x ∈ W ∧ X *ᵥ x = l • x := by
    intro x
    rw [hS, Submodule.mem_inf, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
  have hSinv : ∀ g, ∀ x ∈ S, U g *ᵥ x ∈ S := by
    intro g x hx
    rw [hmemS] at hx ⊢
    refine ⟨hWinv g x hx.1, ?_⟩
    rw [mulVec_mulVec, ← hcomm g, ← mulVec_mulVec, hx.2, mulVec_smul]
  have hvS : (v : n → ℂ) ∈ S := by
    rw [hmemS]
    refine ⟨v.2, ?_⟩
    have h1 := hv.apply_eq_smul
    have h2 := congrArg Subtype.val h1
    simpa [f, Matrix.toLin'_apply] using h2
  have hSne : S ≠ ⊥ := by
    intro h
    rw [h] at hvS
    have : (v : n → ℂ) = 0 := (Submodule.mem_bot ℂ).mp hvS
    exact hv.2 (Subtype.ext this)
  rcases hirr S inf_le_left hSinv with h | h
  · exact absurd h hSne
  · intro x hx
    rw [← h] at hx
    exact ((hmemS x).mp hx).2

lemma trace_eq_of_eigen {n : Type} [Fintype n] [DecidableEq n] (W : Submodule ℂ (n → ℂ))
    (X : Matrix n n ℂ) (l : ℂ) (hl0 : l ≠ 0) (hXW : ∀ v, X *ᵥ v ∈ W)
    (hl : ∀ v ∈ W, X *ᵥ v = l • v) :
    trace X = l * (Module.finrank ℂ W : ℂ) := by
  have hproj : LinearMap.IsProj W (l⁻¹ • Matrix.toLin' X) := by
    refine ⟨fun x => ?_, fun x hx => ?_⟩
    · simp only [LinearMap.smul_apply, Matrix.toLin'_apply]
      exact W.smul_mem _ (hXW x)
    · simp only [LinearMap.smul_apply, Matrix.toLin'_apply]
      rw [hl x hx, smul_smul, inv_mul_cancel₀ hl0, one_smul]
  have h1 := hproj.trace
  rw [map_smul, Matrix.trace_toLin'_eq, smul_eq_mul] at h1
  rw [← h1, ← mul_assoc, mul_inv_cancel₀ hl0, one_mul]



open scoped MatrixOrder ComplexOrder

lemma traceNorm_herm {n : Type} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ)
    (hH : H.IsHermitian) : WildeQIT.traceNorm H = ∑ j, |hH.eigenvalues j| := by
  set U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ) with hUdef
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hspec : H = U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star U := by
    conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]
  set S : Matrix n n ℂ := U * diagonal (fun j => ((|hH.eigenvalues j| : ℝ) : ℂ)) * star U
    with hSdef
  have hS0 : 0 ≤ S := by
    rw [Matrix.nonneg_iff_posSemidef, hSdef, Matrix.star_eq_conjTranspose]
    apply Matrix.PosSemidef.mul_mul_conjTranspose_same
    apply Matrix.PosSemidef.diagonal
    intro j
    simp only [Pi.zero_apply]
    exact_mod_cast abs_nonneg _
  have key : ∀ (D1 : n → ℂ), U * diagonal D1 * star U * (U * diagonal D1 * star U) =
      U * diagonal (fun j => D1 j * D1 j) * star U := by
    intro D1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U) U, hUU, Matrix.one_mul, ← Matrix.mul_assoc (diagonal D1),
      diagonal_mul_diagonal]
  have hSS : S * S = Hᴴ * H := by
    rw [hH.eq]
    conv_rhs => rw [hspec]
    rw [hSdef, key, key]
    have hd : (fun j => ((|hH.eigenvalues j| : ℝ) : ℂ) * ((|hH.eigenvalues j| : ℝ) : ℂ)) =
        (fun j => (RCLike.ofReal ∘ hH.eigenvalues) j * (RCLike.ofReal ∘ hH.eigenvalues) j) := by
      funext j
      simp only [Function.comp_apply]
      have := abs_mul_abs_self (hH.eigenvalues j)
      norm_cast
      rw [this]
      rfl
    rw [hd]
  unfold WildeQIT.traceNorm
  rw [CFC.sqrt_unique hSS hS0, hSdef, trace_mul_cycle, hUU, Matrix.one_mul, trace_diagonal,
    Complex.re_sum]
  simp

lemma sum_quad_eq_trace {n : Type} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ)
    (hH : H.IsHermitian) (M : Matrix n n ℂ) :
    ∑ j, star ⇑(hH.eigenvectorBasis j) ⬝ᵥ (M *ᵥ ⇑(hH.eigenvectorBasis j)) = trace M := by
  set U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ) with hUdef
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  have h1 : trace M = trace (star U * M * U) := by
    rw [trace_mul_cycle, hUU', Matrix.one_mul]
  rw [h1]
  unfold trace
  apply Finset.sum_congr rfl
  intro j _
  simp only [diag, Matrix.mul_apply, dotProduct, mulVec, Matrix.star_apply, hUdef,
    Matrix.IsHermitian.eigenvectorUnitary_apply, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

lemma tdist_le {n : Type} [Fintype n] [DecidableEq n] (ξ τ : Matrix n n ℂ)
    (hξ : ξ.IsHermitian) (hτ : τ.IsHermitian) (r : ℝ)
    (hξpos : ∀ u : n → ℂ, 0 ≤ (star u ⬝ᵥ (ξ *ᵥ u)).re)
    (hdom : ∀ u : n → ℂ, r * (star u ⬝ᵥ (ξ *ᵥ u)).re ≤ (star u ⬝ᵥ (τ *ᵥ u)).re)
    (htrξ : (trace ξ).re = 1) (htrτ : (trace τ).re = 1) : tdist ξ τ ≤ 2 * (1 - r) := by
  have hH : (ξ - τ).IsHermitian := hξ.sub hτ
  unfold tdist
  rw [traceNorm_herm _ hH]
  set u := fun j => ⇑(hH.eigenvectorBasis j) with hu
  have heig : ∀ j, hH.eigenvalues j = (star (u j) ⬝ᵥ (ξ *ᵥ u j)).re -
      (star (u j) ⬝ᵥ (τ *ᵥ u j)).re := by
    intro j
    rw [hH.eigenvalues_eq j, sub_mulVec, dotProduct_sub]
    simp [hu]
  have hsξ := sum_quad_eq_trace _ hH ξ
  have hsτ := sum_quad_eq_trace _ hH τ
  have hsξ' : ∑ j, (star (u j) ⬝ᵥ (ξ *ᵥ u j)).re = 1 := by
    rw [← htrξ, ← hsξ, Complex.re_sum]
  have hsτ' : ∑ j, (star (u j) ⬝ᵥ (τ *ᵥ u j)).re = 1 := by
    rw [← htrτ, ← hsτ, Complex.re_sum]
  have hr : 0 ≤ 1 - r := by
    have : ∑ j, (r * (star (u j) ⬝ᵥ (ξ *ᵥ u j)).re) ≤ ∑ j, (star (u j) ⬝ᵥ (τ *ᵥ u j)).re :=
      Finset.sum_le_sum (fun j _ => hdom (u j))
    rw [← Finset.mul_sum, hsξ', hsτ'] at this
    linarith
  have hbound : ∀ j, |hH.eigenvalues j| ≤ (1 - r) * (star (u j) ⬝ᵥ (ξ *ᵥ u j)).re +
      ((star (u j) ⬝ᵥ (τ *ᵥ u j)).re - r * (star (u j) ⬝ᵥ (ξ *ᵥ u j)).re) := by
    intro j
    rw [heig j]
    have h1 := hξpos (u j)
    have h2 := hdom (u j)
    rw [abs_le]
    constructor
    · nlinarith
    · nlinarith
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hbound j)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hsξ', hsτ'] at hsum
  linarith


lemma ketbra_mulVec {n : Type} [Fintype n] (x v : n → ℂ) :
    ketbra x *ᵥ v = (star x ⬝ᵥ v) • x := by
  unfold ketbra
  rw [vecMulVec_mulVec]
  ext i
  simp [mul_comm]

lemma ketbra_herm {n : Type} (x : n → ℂ) : (ketbra x)ᴴ = ketbra x := by
  unfold ketbra
  rw [conjTranspose_vecMulVec, star_star]

lemma trace_ketbra {n : Type} [Fintype n] (x : n → ℂ) : trace (ketbra x) = star x ⬝ᵥ x := by
  unfold ketbra
  rw [trace_vecMulVec, dotProduct_comm]

lemma norm_sub_sq_expand (h s : ℂ) (q : ℝ) :
    ‖h - (q : ℂ) * s‖ ^ 2 = ‖h‖ ^ 2 - 2 * q * (star h * s).re + q ^ 2 * ‖s‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

lemma norm_sq_eq_re (s : ℂ) : ‖s‖ ^ 2 = (s * star s).re := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

lemma frame_ineq {q : ℕ} (hq : 0 < q) {ι : Type} [Fintype ι] (c : ι → ℝ) (hc : ∀ k, 0 ≤ c k)
    (b : ι → Fin q → ℂ)
    (hF2 : ∀ v : Fin q → ℂ, ∑ k, ((c k : ℂ) * (star (b k) ⬝ᵥ v)) • b k = ((q : ℂ)⁻¹) • v)
    (h : ι → ℂ) (v : Fin q → ℂ) (hv : v = ∑ k, ((c k : ℂ) * h k) • b k) :
    (q : ℝ) * (star v ⬝ᵥ v).re ≤ ∑ k, c k * ‖h k‖ ^ 2 := by
  set s : ι → ℂ := fun k => star (b k) ⬝ᵥ v with hs
  have hstarv : star v = ∑ k, ((c k : ℂ) * star (h k)) • star (b k) := by
    rw [hv, star_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [star_smul, star_mul', Complex.star_def, Complex.conj_ofReal]
  have e1 : ∑ k, (c k : ℂ) * (star (h k) * s k) = star v ⬝ᵥ v := by
    rw [hstarv, sum_dotProduct]
    apply Finset.sum_congr rfl
    intro k _
    rw [smul_dotProduct, smul_eq_mul, mul_assoc]
  have e2 : ∑ k, (c k : ℂ) * (s k * star (s k)) = ((q : ℂ)⁻¹) * (star v ⬝ᵥ v) := by
    have h1 : ∀ k, star (s k) = star v ⬝ᵥ b k := by
      intro k
      rw [hs, star_dotProduct v (b k)]
    simp_rw [h1]
    have h2 : star v ⬝ᵥ (∑ k, ((c k : ℂ) * s k) • b k) = star v ⬝ᵥ (((q : ℂ)⁻¹) • v) := by
      rw [hF2 v]
    rw [dotProduct_sum, dotProduct_smul] at h2
    simp only [dotProduct_smul, smul_eq_mul] at h2
    rw [← h2]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hpos : 0 ≤ ∑ k, c k * ‖h k - (((q : ℝ)) : ℂ) * s k‖ ^ 2 :=
    Finset.sum_nonneg (fun k _ => mul_nonneg (hc k) (by positivity))
  simp only [norm_sub_sq_expand, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib] at hpos
  have e1' : ∑ k, c k * (2 * q * (star (h k) * s k).re) = 2 * q * (star v ⬝ᵥ v).re := by
    rw [← e1, Complex.re_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Complex.re_ofReal_mul]
    ring
  have e2' : ∑ k, c k * ((q : ℝ) ^ 2 * ‖s k‖ ^ 2) = (q : ℝ) * (star v ⬝ᵥ v).re := by
    have : ∑ k, c k * ‖s k‖ ^ 2 = (q : ℝ)⁻¹ * (star v ⬝ᵥ v).re := by
      have h3 := congrArg Complex.re e2
      rw [Complex.re_sum] at h3
      simp only [Complex.re_ofReal_mul] at h3
      rw [Finset.sum_congr rfl (fun k _ => by rw [norm_sq_eq_re (s k)]), h3]
      rw [show ((q : ℂ)⁻¹) = (((q : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
    calc ∑ k, c k * ((q : ℝ) ^ 2 * ‖s k‖ ^ 2) = (q : ℝ) ^ 2 * ∑ k, c k * ‖s k‖ ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring
      _ = (q : ℝ) * (star v ⬝ᵥ v).re := by
          rw [this]
          have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
          field_simp
  rw [e1', e2'] at hpos
  linarith


lemma quad_reducedFirst {p q : ℕ} (Ψ : Fin p × Fin q → ℂ) (u : Fin p → ℂ) :
    star u ⬝ᵥ (reducedFirst Ψ *ᵥ u) =
      star (fun j => ∑ i, star (u i) * Ψ (i, j)) ⬝ᵥ (fun j => ∑ i, star (u i) * Ψ (i, j)) := by
  have lhs : star u ⬝ᵥ (reducedFirst Ψ *ᵥ u) =
      ∑ i, ∑ i', ∑ j, star (u i) * Ψ (i, j) * (star (Ψ (i', j)) * u i') := by
    simp only [dotProduct, mulVec, reducedFirst, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro i' _
    apply Finset.sum_congr rfl; intro j _
    rw [Complex.star_def]
    ring
  have rhs : star (fun j => ∑ i, star (u i) * Ψ (i, j)) ⬝ᵥ (fun j => ∑ i, star (u i) * Ψ (i, j)) =
      ∑ j, ∑ i', ∑ i, star (u i') * Ψ (i', j) * (star (Ψ (i, j)) * u i) := by
    simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, Finset.mul_sum,
      Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro i' _
    apply Finset.sum_congr rfl; intro i _
    ring
  rw [lhs, rhs]
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.sum_comm]

lemma main_bound {p q : ℕ} (hq : 0 < q) {ι : Type} [Fintype ι] (c : ι → ℝ) (hc0 : ∀ k, 0 ≤ c k)
    (a : ι → Fin p → ℂ) (b : ι → Fin q → ℂ) (ha : ∀ k, star (a k) ⬝ᵥ a k = 1)
    (D : ℝ) (hD : 0 < D) (Ψ : Fin p × Fin q → ℂ) (hΨ : star Ψ ⬝ᵥ Ψ = 1)
    (hF1 : ∑ k, ((c k : ℂ) * (star (prodVec (a k) (b k)) ⬝ᵥ Ψ)) • prodVec (a k) (b k) =
      ((D : ℂ)⁻¹) • Ψ)
    (hF2 : ∀ v : Fin q → ℂ, ∑ k, ((c k : ℂ) * (star (b k) ⬝ᵥ v)) • b k = ((q : ℂ)⁻¹) • v) :
    ∃ τ ∈ convexHull ℝ (Set.range fun k => ketbra (a k)),
      tdist (reducedFirst Ψ) τ ≤ 2 * (1 - (q : ℝ) / D) := by
  set f : ι → ℂ := fun k => star (prodVec (a k) (b k)) ⬝ᵥ Ψ with hf
  set μ : ι → ℝ := fun k => D * c k * ‖f k‖ ^ 2 with hμ
  set τ : Matrix (Fin p) (Fin p) ℂ := ∑ k, μ k • ketbra (a k) with hτ
  have hμ0 : ∀ k, 0 ≤ μ k := fun k => by
    have := hc0 k
    positivity
  have hsumf : ∑ k, c k * ‖f k‖ ^ 2 = D⁻¹ := by
    have h1 := congrArg (fun w => star Ψ ⬝ᵥ w) hF1
    simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul, hΨ, mul_one] at h1
    have h2 : ∀ k, star Ψ ⬝ᵥ prodVec (a k) (b k) = star (f k) := by
      intro k
      rw [hf, star_dotProduct]
    simp only [h2] at h1
    have h3 := congrArg Complex.re h1
    rw [Complex.re_sum] at h3
    rw [show ((D : ℂ)⁻¹) = ((D⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re] at h3
    rw [← h3]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_assoc, Complex.re_ofReal_mul, norm_sq_eq_re]
  have hμ1 : ∑ k, μ k = 1 := by
    simp only [hμ, mul_assoc]
    rw [← Finset.mul_sum, hsumf]
    field_simp
  have hΨrep : Ψ = ∑ k, ((D : ℂ) * ((c k : ℂ) * f k)) • prodVec (a k) (b k) := by
    have h1 := congrArg (fun w => (D : ℂ) • w) hF1
    simp only [Finset.smul_sum, smul_smul] at h1
    rw [h1]
    have hD' : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
    rw [mul_inv_cancel₀ hD', one_smul]
  have hξH : (reducedFirst Ψ).IsHermitian := by
    unfold Matrix.IsHermitian
    ext i i'
    simp only [conjTranspose_apply, reducedFirst, star_sum, star_mul']
    apply Finset.sum_congr rfl
    intro j _
    simp only [Complex.star_def, Complex.conj_conj]
    ring
  have hτH : τ.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [hτ, conjTranspose_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [conjTranspose_smul, ketbra_herm, star_trivial]
  have hξpos : ∀ u : Fin p → ℂ, 0 ≤ (star u ⬝ᵥ (reducedFirst Ψ *ᵥ u)).re := by
    intro u
    rw [quad_reducedFirst]
    simp only [dotProduct, Complex.re_sum, Pi.star_apply]
    apply Finset.sum_nonneg
    intro j _
    rw [mul_comm, ← norm_sq_eq_re]
    positivity
  have htrξ : (trace (reducedFirst Ψ)).re = 1 := by
    have : trace (reducedFirst Ψ) = star Ψ ⬝ᵥ Ψ := by
      simp only [trace, diag, reducedFirst, dotProduct, Fintype.sum_prod_type, Pi.star_apply]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      rw [Complex.star_def, mul_comm]
    rw [this, hΨ, Complex.one_re]
  have htrτ : (trace τ).re = 1 := by
    rw [hτ, trace_sum]
    simp only [trace_smul, trace_ketbra, ha, Complex.re_sum]
    rw [← hμ1]
    apply Finset.sum_congr rfl
    intro k _
    simp
  have hdom : ∀ u : Fin p → ℂ, ((q : ℝ) / D) * (star u ⬝ᵥ (reducedFirst Ψ *ᵥ u)).re ≤
      (star u ⬝ᵥ (τ *ᵥ u)).re := by
    intro u
    set ψ : Fin q → ℂ := fun j => ∑ i, star (u i) * Ψ (i, j) with hψ
    set h : ι → ℂ := fun k => (D : ℂ) * f k * (star u ⬝ᵥ a k) with hh
    have hψrep : ψ = ∑ k, ((c k : ℂ) * h k) • b k := by
      funext j
      simp only [hψ, hh, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct, Pi.star_apply]
      conv_lhs => rw [hΨrep]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, prodVec, Finset.mul_sum,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _
      apply Finset.sum_congr rfl; intro i _
      ring
    have hfr := frame_ineq hq c hc0 b hF2 h ψ hψrep
    have hτu : (star u ⬝ᵥ (τ *ᵥ u)).re = ∑ k, μ k * ‖star u ⬝ᵥ a k‖ ^ 2 := by
      rw [hτ, sum_mulVec, dotProduct_sum, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [smul_mulVec, ketbra_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul,
        Complex.real_smul, Complex.re_ofReal_mul, star_dotProduct (a k) u,
        norm_sq_eq_re (star u ⬝ᵥ a k), mul_comm (star u ⬝ᵥ a k)]
    rw [quad_reducedFirst, hτu]
    have hsum : ∑ k, c k * ‖h k‖ ^ 2 = D * ∑ k, μ k * ‖star u ⬝ᵥ a k‖ ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp only [hh, hμ, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD]
      ring
    rw [hsum] at hfr
    rw [div_mul_eq_mul_div, div_le_iff₀ hD]
    linarith
  exact ⟨τ, Convex.sum_mem (convex_convexHull ℝ _) (fun k _ => hμ0 k) hμ1
      (fun k _ => subset_convexHull ℝ _ ⟨k, rfl⟩),
    tdist_le (reducedFirst Ψ) τ hξH hτH ((q : ℝ) / D) hξpos hdom htrξ htrτ⟩


/-! ## Representation part -/

lemma repMat_unitary {d p : ℕ}
    (ρ : Matrix.unitaryGroup (Fin d) ℂ →* Matrix.unitaryGroup (Fin p) ℂ)
    (g : Matrix.unitaryGroup (Fin d) ℂ) : (repMat ρ g)ᴴ * repMat ρ g = 1 := by
  unfold repMat
  rw [← Matrix.star_eq_conjTranspose]
  exact Unitary.star_mul_self_of_mem (ρ g).2

lemma repMat_mul {d p : ℕ}
    (ρ : Matrix.unitaryGroup (Fin d) ℂ →* Matrix.unitaryGroup (Fin p) ℂ)
    (g h : Matrix.unitaryGroup (Fin d) ℂ) : repMat ρ (g * h) = repMat ρ g * repMat ρ h := by
  unfold repMat
  rw [map_mul]
  rfl

lemma unitary_norm {n : Type} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ) (hU : Uᴴ * U = 1)
    (v : n → ℂ) : star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ v := by
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hU, vecMul_one]

lemma kron_unitary {p q : ℕ} (A : Matrix (Fin p) (Fin p) ℂ) (B : Matrix (Fin q) (Fin q) ℂ)
    (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) : (A ⊗ₖ B)ᴴ * (A ⊗ₖ B) = 1 := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, hA, hB, one_kronecker_one]

lemma kron_mulVec_prodVec {p q : ℕ} (A : Matrix (Fin p) (Fin p) ℂ) (B : Matrix (Fin q) (Fin q) ℂ)
    (u : Fin p → ℂ) (v : Fin q → ℂ) :
    (A ⊗ₖ B) *ᵥ prodVec u v = prodVec (A *ᵥ u) (B *ᵥ v) := by
  funext x
  obtain ⟨i, j⟩ := x
  simp only [mulVec, dotProduct, kroneckerMap_apply, prodVec, Fintype.sum_prod_type,
    Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i' _
  apply Finset.sum_congr rfl; intro j' _
  ring

lemma ketbra_conj {n : Type} [Fintype n] (M : Matrix n n ℂ) (v : n → ℂ) :
    ketbra (M *ᵥ v) = M * ketbra v * Mᴴ := by
  unfold ketbra
  rw [mul_vecMulVec, vecMulVec_mul, star_mulVec]

lemma prodVec_norm {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ) :
    star (prodVec a b) ⬝ᵥ prodVec a b = (star a ⬝ᵥ a) * (star b ⬝ᵥ b) := by
  simp only [dotProduct, prodVec, Pi.star_apply, Fintype.sum_prod_type, Finset.sum_mul_sum,
    star_mul']
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

lemma vnorm_eq_one {n : Type} [Fintype n] (v : n → ℂ) (h : ArgmaxDeFinetti.vnorm v = 1) :
    star v ⬝ᵥ v = 1 := by
  unfold ArgmaxDeFinetti.vnorm at h
  rw [Real.sqrt_eq_one] at h
  simp only [dotProduct, Pi.star_apply]
  have : ∑ i, star (v i) * v i = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.star_def, Complex.conj_mul']
  rw [this, h]
  simp

lemma exists_comm_comb {G : Type} [TopologicalSpace G] [CompactSpace G] [Mul G] [Nonempty G]
    {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (U : G → Matrix n n ℂ) (V : G → Matrix m m ℂ)
    (hU : ∀ h, (U h)ᴴ * U h = 1) (hV : ∀ h, (V h)ᴴ * V h = 1)
    (w : G → n → ℂ) (b : G → m → ℂ) (hw : Continuous w) (hb : Continuous b)
    (hUw : ∀ h g, U h *ᵥ w g = w (h * g)) (hVb : ∀ h g, V h *ᵥ b g = b (h * g)) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ) (g : ι → G), (∀ k, 0 ≤ c k) ∧ ∑ k, c k = 1 ∧
      (∀ h, U h * (∑ k, c k • ketbra (w (g k))) = (∑ k, c k • ketbra (w (g k))) * U h) ∧
      (∀ h, V h * (∑ k, c k • ketbra (b (g k))) = (∑ k, c k • ketbra (b (g k))) * V h) := by
  classical
  let Φ : G → Matrix n n ℂ × Matrix m m ℂ := fun g => (ketbra (w g), ketbra (b g))
  have hΦ_cont : Continuous Φ :=
    (hw.matrix_vecMulVec (continuous_star.comp hw)).prodMk
      (hb.matrix_vecMulVec (continuous_star.comp hb))
  have hK : IsCompact (Set.range Φ) := isCompact_range hΦ_cont
  have hKne : (Set.range Φ).Nonempty := Set.range_nonempty Φ
  have hSK : ∀ UV ∈ Set.range (fun h => (U h, V h)), ∀ Z ∈ Set.range Φ,
      conjL UV.1 UV.2 Z ∈ Set.range Φ := by
    rintro _ ⟨h, rfl⟩ _ ⟨g, rfl⟩
    refine ⟨h * g, ?_⟩
    show (ketbra (w (h * g)), ketbra (b (h * g))) =
      (U h * ketbra (w g) * (U h)ᴴ, V h * ketbra (b g) * (V h)ᴴ)
    rw [← ketbra_conj, ← ketbra_conj, hUw, hVb]
  have hS : ∀ UV ∈ Set.range (fun h => (U h, V h)), UV.1ᴴ * UV.1 = 1 ∧ UV.2ᴴ * UV.2 = 1 := by
    rintro _ ⟨h, rfl⟩
    exact ⟨hU h, hV h⟩
  obtain ⟨Z0, hZ0, hfix⟩ := exists_fixed (Set.range Φ) hK hKne _ hS hSK
  obtain ⟨ι, hι, c, z, hc0, hc1, hzK, hZ0eq⟩ := mem_convexHull_iff_exists_fintype.mp hZ0
  choose g hg using hzK
  have hX0 : Z0.1 = ∑ k, c k • ketbra (w (g k)) := by
    rw [← hZ0eq, Prod.fst_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Prod.smul_fst, ← hg k]
  have hY0 : Z0.2 = ∑ k, c k • ketbra (b (g k)) := by
    rw [← hZ0eq, Prod.snd_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Prod.smul_snd, ← hg k]
  refine ⟨ι, hι, c, g, hc0, hc1, ?_, ?_⟩
  · intro h
    rw [← hX0]
    have e : U h * Z0.1 * (U h)ᴴ = Z0.1 := congrArg Prod.fst (hfix _ ⟨h, rfl⟩)
    calc U h * Z0.1 = U h * Z0.1 * ((U h)ᴴ * U h) := by rw [hU h, Matrix.mul_one]
      _ = (U h * Z0.1 * (U h)ᴴ) * U h := by simp only [Matrix.mul_assoc]
      _ = Z0.1 * U h := by rw [e]
  · intro h
    rw [← hY0]
    have e : V h * Z0.2 * (V h)ᴴ = Z0.2 := congrArg Prod.snd (hfix _ ⟨h, rfl⟩)
    calc V h * Z0.2 = V h * Z0.2 * ((V h)ᴴ * V h) := by rw [hV h, Matrix.mul_one]
      _ = (V h * Z0.2 * (V h)ᴴ) * V h := by simp only [Matrix.mul_assoc]
      _ = Z0.2 * V h := by rw [e]

lemma comb_mulVec {n ι : Type} [Fintype n] [Fintype ι] (c : ι → ℝ) (x : ι → n → ℂ)
    (v : n → ℂ) :
    (∑ k, c k • ketbra (x k)) *ᵥ v = ∑ k, ((c k : ℂ) * (star (x k) ⬝ᵥ v)) • x k := by
  rw [sum_mulVec]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_mulVec, ketbra_mulVec, ← smul_assoc, Complex.real_smul]

lemma comb_trace {n ι : Type} [Fintype n] [Fintype ι] (c : ι → ℝ) (hc1 : ∑ k, c k = 1)
    (x : ι → n → ℂ) (hx1 : ∀ k, star (x k) ⬝ᵥ x k = 1) :
    trace (∑ k, c k • ketbra (x k)) = 1 := by
  rw [trace_sum]
  simp only [trace_smul, trace_ketbra, hx1]
  have : ∑ k, (c k • (1 : ℂ)) = ((∑ k, c k : ℝ) : ℂ) := by
    push_cast
    apply Finset.sum_congr rfl
    intro k _
    rw [Complex.real_smul, mul_one]
  rw [this, hc1]
  simp

lemma comb_herm {n ι : Type} [Fintype n] [Fintype ι] (c : ι → ℝ) (x : ι → n → ℂ) :
    (∑ k, c k • ketbra (x k))ᴴ = ∑ k, c k • ketbra (x k) := by
  rw [conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [conjTranspose_smul, ketbra_herm, star_trivial]

lemma frame_of_comm {n α ι : Type} [Fintype n] [DecidableEq n] [Fintype ι]
    (W : Submodule ℂ (n → ℂ)) (hW0 : W ≠ ⊥) (U : α → Matrix n n ℂ)
    (hWinv : ∀ g, ∀ v ∈ W, U g *ᵥ v ∈ W)
    (hirr : ∀ S : Submodule ℂ (n → ℂ), S ≤ W → (∀ g, ∀ v ∈ S, U g *ᵥ v ∈ S) → S = ⊥ ∨ S = W)
    (c : ι → ℝ) (hc1 : ∑ k, c k = 1) (x : ι → n → ℂ) (hxW : ∀ k, x k ∈ W)
    (hx1 : ∀ k, star (x k) ⬝ᵥ x k = 1)
    (hcomm : ∀ g, U g * (∑ k, c k • ketbra (x k)) = (∑ k, c k • ketbra (x k)) * U g) :
    ∀ v ∈ W, ∑ k, ((c k : ℂ) * (star (x k) ⬝ᵥ v)) • x k =
      ((((Module.finrank ℂ W : ℕ) : ℝ) : ℂ))⁻¹ • v := by
  classical
  have hXW : ∀ v, (∑ k, c k • ketbra (x k)) *ᵥ v ∈ W := by
    intro v
    rw [comb_mulVec]
    exact W.sum_mem (fun k _ => W.smul_mem _ (hxW k))
  obtain ⟨l, hl⟩ := schur_eigen W hW0 U hWinv hirr _ (fun v _ => hXW v) hcomm
  have htr := comb_trace c hc1 x hx1
  have hl0 : l ≠ 0 := by
    intro hl0
    have hXX : (∑ k, c k • ketbra (x k)) * (∑ k, c k • ketbra (x k)) = 0 := by
      apply ext_of_mulVec_single
      intro i
      rw [← mulVec_mulVec, hl _ (hXW _), hl0, zero_smul, zero_mulVec]
    have h0 : (∑ k, c k • ketbra (x k)) = 0 := by
      rw [← Matrix.conjTranspose_mul_self_eq_zero, comb_herm, hXX]
    rw [h0, trace_zero] at htr
    exact zero_ne_one htr
  have hlD := trace_eq_of_eigen W _ l hl0 hXW hl
  rw [htr] at hlD
  have hD0 : (Module.finrank ℂ W : ℂ) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hlD
    exact one_ne_zero hlD
  have hlval : l = ((((Module.finrank ℂ W : ℕ) : ℝ) : ℂ))⁻¹ := by
    rw [Complex.ofReal_natCast]
    exact eq_inv_of_mul_eq_one_left hlD.symm
  intro v hv
  rw [← comb_mulVec, hl v hv, hlval]

lemma exists_frame {d p q : ℕ}
    (ρμ : Matrix.unitaryGroup (Fin d) ℂ →* Matrix.unitaryGroup (Fin p) ℂ)
    (ρν : Matrix.unitaryGroup (Fin d) ℂ →* Matrix.unitaryGroup (Fin q) ℂ)
    (hcμ : IsContinuousRep ρμ) (hcν : IsContinuousRep ρν) (hiν : IsIrreducibleRep ρν)
    (vμ : Fin p → ℂ) (vν : Fin q → ℂ) (hvμ : star vμ ⬝ᵥ vμ = 1) (hvν : star vν ⬝ᵥ vν = 1)
    (hW : IsIrreducibleSub ρμ ρν (cyclicSpan ρμ ρν vμ vν)) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ) (g : ι → Matrix.unitaryGroup (Fin d) ℂ),
      (∀ k, 0 ≤ c k) ∧
      (∀ Ψ ∈ cyclicSpan ρμ ρν vμ vν,
        ∑ k, ((c k : ℂ) * (star (prodVec (repMat ρμ (g k) *ᵥ vμ) (repMat ρν (g k) *ᵥ vν)) ⬝ᵥ Ψ)) •
          prodVec (repMat ρμ (g k) *ᵥ vμ) (repMat ρν (g k) *ᵥ vν) =
          ((((Module.finrank ℂ (cyclicSpan ρμ ρν vμ vν) : ℕ) : ℝ) : ℂ))⁻¹ • Ψ) ∧
      (∀ v : Fin q → ℂ, ∑ k, ((c k : ℂ) * (star (repMat ρν (g k) *ᵥ vν) ⬝ᵥ v)) •
          (repMat ρν (g k) *ᵥ vν) = ((q : ℂ)⁻¹) • v) := by
  classical
  have hb_cont : Continuous (fun g => repMat ρν g *ᵥ vν) :=
    hcν.matrix_mulVec continuous_const
  have ha_cont : Continuous (fun g => repMat ρμ g *ᵥ vμ) :=
    hcμ.matrix_mulVec continuous_const
  have hw_cont : Continuous (fun g => prodVec (repMat ρμ g *ᵥ vμ) (repMat ρν g *ᵥ vν)) := by
    apply continuous_pi
    intro x
    exact ((continuous_apply x.1).comp ha_cont).mul ((continuous_apply x.2).comp hb_cont)
  have hUw : ∀ h g, (repMat ρμ h ⊗ₖ repMat ρν h) *ᵥ
      prodVec (repMat ρμ g *ᵥ vμ) (repMat ρν g *ᵥ vν) =
      prodVec (repMat ρμ (h * g) *ᵥ vμ) (repMat ρν (h * g) *ᵥ vν) := by
    intro h g
    rw [kron_mulVec_prodVec, mulVec_mulVec, mulVec_mulVec, ← repMat_mul, ← repMat_mul]
  have hVb : ∀ h g, repMat ρν h *ᵥ (repMat ρν g *ᵥ vν) = repMat ρν (h * g) *ᵥ vν := by
    intro h g
    rw [mulVec_mulVec, ← repMat_mul]
  obtain ⟨ι, hι, c, g, hc0, hc1, hcX, hcY⟩ := exists_comm_comb
    (fun h => repMat ρμ h ⊗ₖ repMat ρν h) (repMat ρν)
    (fun h => kron_unitary _ _ (repMat_unitary ρμ h) (repMat_unitary ρν h)) (repMat_unitary ρν)
    _ _ hw_cont hb_cont hUw hVb
  have hgen : ∀ g', (repMat ρμ g' ⊗ₖ repMat ρν g') *ᵥ prodVec vμ vν =
      prodVec (repMat ρμ g' *ᵥ vμ) (repMat ρν g' *ᵥ vν) := fun g' => kron_mulVec_prodVec _ _ _ _
  have hwW : ∀ g', prodVec (repMat ρμ g' *ᵥ vμ) (repMat ρν g' *ᵥ vν) ∈
      cyclicSpan ρμ ρν vμ vν := fun g' => Submodule.subset_span ⟨g', hgen g'⟩
  have hWinv : ∀ h, ∀ v ∈ cyclicSpan ρμ ρν vμ vν,
      (repMat ρμ h ⊗ₖ repMat ρν h) *ᵥ v ∈ cyclicSpan ρμ ρν vμ vν := by
    intro h v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g', rfl⟩ := hx
      dsimp only
      rw [hgen g', hUw]
      exact hwW _
    | zero => rw [mulVec_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [mulVec_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [mulVec_smul]; exact Submodule.smul_mem _ r hx
  have hbn : ∀ g', star (repMat ρν g' *ᵥ vν) ⬝ᵥ (repMat ρν g' *ᵥ vν) = 1 := fun g' => by
    rw [unitary_norm _ (repMat_unitary ρν g'), hvν]
  have hwn : ∀ g', star (prodVec (repMat ρμ g' *ᵥ vμ) (repMat ρν g' *ᵥ vν)) ⬝ᵥ
      prodVec (repMat ρμ g' *ᵥ vμ) (repMat ρν g' *ᵥ vν) = 1 := fun g' => by
    rw [prodVec_norm, unitary_norm _ (repMat_unitary ρμ g'), hvμ, hbn, one_mul]
  refine ⟨ι, hι, c, g, hc0, ?_, ?_⟩
  · exact frame_of_comm (cyclicSpan ρμ ρν vμ vν) hW.1 (fun h => repMat ρμ h ⊗ₖ repMat ρν h)
      hWinv hW.2 c hc1 _ (fun k => hwW (g k)) (fun k => hwn (g k)) hcX
  · intro v
    have hq : 0 < q := hiν.1
    have : Nontrivial (Fin q → ℂ) := by
      have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
      infer_instance
    have := frame_of_comm (⊤ : Submodule ℂ (Fin q → ℂ)) top_ne_bot (repMat ρν)
      (fun _ _ _ => Submodule.mem_top) (fun S _ hS' => hiν.2 S hS') c hc1 _
      (fun _ => Submodule.mem_top) (fun k => hbn (g k)) hcY v Submodule.mem_top
    rw [this, finrank_top, Module.finrank_fin_fun, Complex.ofReal_natCast]

end P2M_39900f60

open P2M_39900f60 in
theorem solution (d p q : ℕ)
    (ρμ : Matrix.unitaryGroup (Fin d) ℂ →* Matrix.unitaryGroup (Fin p) ℂ)
    (ρν : Matrix.unitaryGroup (Fin d) ℂ →* Matrix.unitaryGroup (Fin q) ℂ)
    (hcμ : IsContinuousRep ρμ) (hcν : IsContinuousRep ρν)
    (hiμ : IsIrreducibleRep ρμ) (hiν : IsIrreducibleRep ρν)
    (vμ : Fin p → ℂ) (vν : Fin q → ℂ) (hvμ : ArgmaxDeFinetti.vnorm vμ = 1) (hvν : ArgmaxDeFinetti.vnorm vν = 1)
    (hW : IsIrreducibleSub ρμ ρν (cyclicSpan ρμ ρν vμ vν))
    (Ψ : Fin p × Fin q → ℂ) (hΨW : Ψ ∈ cyclicSpan ρμ ρν vμ vν) (hΨ : ArgmaxDeFinetti.vnorm Ψ = 1) :
    ∃ τ ∈ coherentHull ρμ vμ,
      tdist (reducedFirst Ψ) τ ≤
        2 * (1 - (q : ℝ) / (Module.finrank ℂ (cyclicSpan ρμ ρν vμ vν) : ℝ)) := by
  have hvμ' := vnorm_eq_one vμ hvμ
  have hvν' := vnorm_eq_one vν hvν
  have hΨ' := vnorm_eq_one Ψ hΨ
  obtain ⟨ι, hι, c, g, hc0, hF1, hF2⟩ :=
    exists_frame ρμ ρν hcμ hcν hiν vμ vν hvμ' hvν' hW
  have hq : 0 < q := hiν.1
  have hD : 0 < (Module.finrank ℂ (cyclicSpan ρμ ρν vμ vν) : ℝ) := by
    have : Module.finrank ℂ (cyclicSpan ρμ ρν vμ vν) ≠ 0 := by
      intro h0
      exact hW.1 (Submodule.finrank_eq_zero.mp h0)
    exact_mod_cast Nat.pos_of_ne_zero this
  obtain ⟨τ, hτ, hbound⟩ := main_bound hq c hc0 (fun k => repMat ρμ (g k) *ᵥ vμ)
    (fun k => repMat ρν (g k) *ᵥ vν)
    (fun k => by rw [unitary_norm _ (repMat_unitary ρμ (g k)), hvμ'])
    _ hD Ψ hΨ' (hF1 Ψ hΨW) hF2
  refine ⟨τ, ?_, hbound⟩
  unfold coherentHull
  refine convexHull_mono ?_ hτ
  rintro _ ⟨k, rfl⟩
  exact ⟨g k, rfl⟩

