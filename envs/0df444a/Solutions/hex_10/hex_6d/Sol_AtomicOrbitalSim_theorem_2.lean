-- Prove2me | solution 1 for AtomicOrbitalSim.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:18:31.709482+00:00
-- url     : https://prove2.me/submissions/5664e62d-5b88-46fe-908f-c5ae1db6834c

import Mathlib
import Definitions.hex_c1.hex_6f.Def_AtomicOrbitalSim_Basic
import Definitions.hex_fe.hex_79.Def_AtomicOrbitalSim_DecayClass
import Theorems.hex_e1.hex_c3.Thm_AtomicOrbitalSim_endmatter_gram_entry_bound
import Theorems.hex_28.hex_83.Thm_AtomicOrbitalSim_lemma_9
import Theorems.hex_fd.hex_e7.Thm_AtomicOrbitalSim_lemma_15

set_option autoImplicit false

open MeasureTheory

open AtomicOrbitalSim

section spectral

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- Entries of `U * diagonal g * Uᴴ`. -/
private lemma conj_diag_entry (U : Matrix ι ι 𝕜) (g : ι → 𝕜) (a b : ι) :
    (U * Matrix.diagonal g * star U) a b = ∑ i, U a i * g i * star (U b i) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.star_apply]

private lemma invSqrt_entry {S : Matrix ι ι 𝕜} (hS : S.IsHermitian) (a b : ι) :
    invSqrt S a b = ∑ i, (hS.eigenvectorUnitary : Matrix ι ι 𝕜) a i *
      (((Real.sqrt (hS.eigenvalues i))⁻¹ : ℝ) : 𝕜) *
        star ((hS.eigenvectorUnitary : Matrix ι ι 𝕜) b i) := by
  unfold invSqrt
  rw [hS.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, conj_diag_entry]
  rfl


/-- `S^{-1/2} S S^{-1/2} = 1` for a Hermitian matrix with positive eigenvalues. -/
private lemma TST_one {S : Matrix ι ι 𝕜} (hS : S.IsHermitian) (hpos : ∀ i, 0 < hS.eigenvalues i) :
    invSqrt S * S * invSqrt S = 1 := by
  set U := hS.eigenvectorUnitary
  set Df := Matrix.diagonal (RCLike.ofReal ∘ (fun x : ℝ => (Real.sqrt x)⁻¹) ∘ hS.eigenvalues :
    ι → 𝕜) with hDf
  set Dl := Matrix.diagonal (RCLike.ofReal ∘ hS.eigenvalues : ι → 𝕜) with hDl
  have h1 : invSqrt S = Unitary.conjStarAlgAut 𝕜 _ U Df := by
    unfold invSqrt
    rw [hS.cfc_eq, Matrix.IsHermitian.cfc]
  have hM : S = Unitary.conjStarAlgAut 𝕜 _ U Dl := hS.spectral_theorem
  calc invSqrt S * S * invSqrt S
      = Unitary.conjStarAlgAut 𝕜 _ U Df * Unitary.conjStarAlgAut 𝕜 _ U Dl *
          Unitary.conjStarAlgAut 𝕜 _ U Df := by
        rw [h1]
        exact congrArg (fun X => Unitary.conjStarAlgAut 𝕜 _ U Df * X *
          Unitary.conjStarAlgAut 𝕜 _ U Df) hM
    _ = Unitary.conjStarAlgAut 𝕜 _ U (Df * Dl * Df) := by rw [map_mul, map_mul]
    _ = 1 := by
        rw [hDf, hDl, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        have hd : (fun i => (RCLike.ofReal ∘ (fun x : ℝ => (Real.sqrt x)⁻¹) ∘ hS.eigenvalues :
            ι → 𝕜) i * (RCLike.ofReal ∘ hS.eigenvalues : ι → 𝕜) i *
            (RCLike.ofReal ∘ (fun x : ℝ => (Real.sqrt x)⁻¹) ∘ hS.eigenvalues : ι → 𝕜) i) =
            fun _ => (1 : 𝕜) := by
          funext i
          simp only [Function.comp_apply]
          have hs : 0 < Real.sqrt (hS.eigenvalues i) := Real.sqrt_pos.mpr (hpos i)
          have hsq : Real.sqrt (hS.eigenvalues i) * Real.sqrt (hS.eigenvalues i) =
              hS.eigenvalues i := Real.mul_self_sqrt (hpos i).le
          have : (Real.sqrt (hS.eigenvalues i))⁻¹ * hS.eigenvalues i *
              (Real.sqrt (hS.eigenvalues i))⁻¹ = 1 := by
            calc _ = (Real.sqrt (hS.eigenvalues i))⁻¹ * (Real.sqrt (hS.eigenvalues i) *
                  Real.sqrt (hS.eigenvalues i)) * (Real.sqrt (hS.eigenvalues i))⁻¹ := by rw [hsq]
              _ = 1 := by field_simp
          rw [← RCLike.ofReal_mul, ← RCLike.ofReal_mul, this, RCLike.ofReal_one]
        rw [hd, Matrix.diagonal_one, map_one]

end spectral

/-- For real Hermitian matrices `S^{-1/2}` is symmetric. -/
private lemma invSqrt_symm {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : S.IsHermitian) (a b : ι) : invSqrt S a b = invSqrt S b a := by
  unfold invSqrt
  rw [hS.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, conj_diag_entry,
    conj_diag_entry]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [star_trivial]
  ring

private lemma gram_symm {ι : Type*} (χ : ι → E3 → ℝ) (p q : ι) : gram χ p q = gram χ q p := by
  unfold gram
  congr 1
  ext x
  ring

private lemma gram_herm {ι : Type*} [Fintype ι] (χ : ι → E3 → ℝ) : (gram χ).IsHermitian := by
  ext p q
  rw [Matrix.conjTranspose_apply, star_trivial, gram_symm]

/-- Entry bounds give block-Frobenius bounds. -/
private lemma blockFrob_le_of_entry {n L : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (M : Matrix (Fin n × Fin L) (Fin n × Fin L) 𝕜) (I J : Fin n) (m : ℝ) (hm : 0 ≤ m)
    (h : ∀ i j, ‖M (I, i) (J, j)‖ ≤ m) : blockFrob M I J ≤ L * m := by
  unfold blockFrob
  have hsq : Real.sqrt (∑ i : Fin L, ∑ j : Fin L, m ^ 2) = L * m := by
    have : ∑ i : Fin L, ∑ j : Fin L, m ^ 2 = ((L : ℝ) * m) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [this, Real.sqrt_sq (by positivity)]
  rw [← hsq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  exact pow_le_pow_left₀ (norm_nonneg _) (h i j) 2

private lemma entry_le_blockFrob {n L : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (M : Matrix (Fin n × Fin L) (Fin n × Fin L) 𝕜) (I J : Fin n) (i j : Fin L) :
    ‖M (I, i) (J, j)‖ ≤ blockFrob M I J := by
  unfold blockFrob
  rw [← Real.sqrt_sq (norm_nonneg (M (I, i) (J, j)))]
  apply Real.sqrt_le_sqrt
  calc ‖M (I, i) (J, j)‖ ^ 2 ≤ ∑ j' : Fin L, ‖M (I, i) (J, j')‖ ^ 2 :=
        Finset.single_le_sum (f := fun j' => ‖M (I, i) (J, j')‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    _ ≤ ∑ i' : Fin L, ∑ j' : Fin L, ‖M (I, i') (J, j')‖ ^ 2 :=
        Finset.single_le_sum (f := fun i' => ∑ j' : Fin L, ‖M (I, i') (J, j')‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.mem_univ i)

/-- Gershgorin-type bound for a symmetric matrix with small absolute row sums. -/
private lemma gersh {ι : Type*} [Fintype ι] (T : Matrix ι ι ℝ) (hT : ∀ p q, T p q = T q p)
    (ε : ℝ) (hrow : ∀ p, ∑ q, |T p q| ≤ ε) (v : ι → ℝ) :
    -(ε * ∑ p, v p ^ 2) ≤ ∑ p, ∑ q, v p * T p q * v q := by
  have hε : 0 ≤ ε ∨ True := Or.inr trivial
  have key : |∑ p, ∑ q, v p * T p q * v q| ≤ ε * ∑ p, v p ^ 2 := by
    calc |∑ p, ∑ q, v p * T p q * v q| ≤ ∑ p, |∑ q, v p * T p q * v q| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p, ∑ q, |v p * T p q * v q| :=
          Finset.sum_le_sum (fun p _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ p, ∑ q, |T p q| * ((v p ^ 2 + v q ^ 2) / 2) := by
          apply Finset.sum_le_sum; intro p _
          apply Finset.sum_le_sum; intro q _
          rw [abs_mul, abs_mul]
          have h2 : 2 * (|v p| * |v q|) ≤ v p ^ 2 + v q ^ 2 := by
            have := two_mul_le_add_sq (|v p|) (|v q|)
            rw [sq_abs, sq_abs] at this
            linarith
          have h0 := abs_nonneg (T p q)
          nlinarith [abs_nonneg (v p), abs_nonneg (v q)]
      _ = (∑ p, v p ^ 2 * ∑ q, |T p q|) / 2 + (∑ q, v q ^ 2 * ∑ p, |T q p|) / 2 := by
          have e1 : ∑ p, ∑ q, |T p q| * ((v p ^ 2 + v q ^ 2) / 2) =
              (∑ p, ∑ q, |T p q| * v p ^ 2) / 2 + (∑ p, ∑ q, |T p q| * v q ^ 2) / 2 := by
            rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun p _ => ?_)
            rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun q _ => ?_)
            ring
          rw [e1, Finset.sum_comm (f := fun p q => |T p q| * v q ^ 2)]
          congr 2
          · refine Finset.sum_congr rfl (fun p _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun q _ => ?_)
            ring
          · refine Finset.sum_congr rfl (fun q _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun p _ => ?_)
            rw [hT p q]
            ring
      _ ≤ (∑ p, v p ^ 2 * ε) / 2 + (∑ q, v q ^ 2 * ε) / 2 := by
          gcongr with p _ q _
          · exact hrow p
          · exact hrow q
      _ = ε * ∑ p, v p ^ 2 := by
          rw [← Finset.sum_mul]
          ring
  have := neg_abs_le (∑ p, ∑ q, v p * T p q * v q)
  linarith


/-- Positivity of the eigenvalues from the lower Rayleigh bound. -/
private lemma eig_pos {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : S.IsHermitian) (A : ℝ) (hA : 0 < A) (hlow : ∀ v : ι → ℝ, A * (v ⬝ᵥ v) ≤ v ⬝ᵥ S.mulVec v)
    (i : ι) : 0 < hS.eigenvalues i := by
  have hev := hS.eigenvalues_eq i
  have hu : ∑ k, ‖(hS.eigenvectorBasis i) k‖ ^ 2 = 1 := by
    have h1 : ‖hS.eigenvectorBasis i‖ = 1 := hS.eigenvectorBasis.orthonormal.1 i
    rw [EuclideanSpace.norm_eq] at h1
    exact Real.sqrt_eq_one.mp h1
  have hvv : (⇑(hS.eigenvectorBasis i) ⬝ᵥ ⇑(hS.eigenvectorBasis i)) = 1 := by
    rw [← hu]
    simp only [dotProduct, Real.norm_eq_abs, sq, abs_mul_abs_self]
  have h := hlow (⇑(hS.eigenvectorBasis i))
  rw [hvv, mul_one] at h
  rw [hev]
  simp only [star_trivial, RCLike.re_to_real]
  linarith

/-- Entry bound for the Gram matrix. -/
private lemma gram_entry {n L : ℕ} (r : Fin n → E3) (β ζ : ℝ) (hβ : 0 < β) (hζ : 0 < ζ)
    (χ : Fin n × Fin L → E3 → ℝ) (hL2 : ∀ p, MemLp (χ p) 2)
    (hdec : ∀ I i, HasDecay (χ (I, i)) (r I) β ζ) (p q : Fin n × Fin L) :
    ‖gram χ p q‖ ≤ 8 * Real.pi * β ^ 2 / ζ ^ 3 * Real.exp (-(ζ / 2) * ‖r p.1 - r q.1‖) := by
  obtain ⟨h1, h2⟩ := endmatter_gram_entry_bound (r p.1) (r q.1) β ζ hβ hζ (χ p) (χ q)
    (hL2 p) (hL2 q) (hdec p.1 p.2) (hdec q.1 q.2)
  have e : -ζ * ‖r p.1 - r q.1‖ / 2 = -(ζ / 2) * ‖r p.1 - r q.1‖ := by ring
  rw [e] at h2
  rw [Real.norm_eq_abs]
  exact h1.trans h2

/-- Row sums of the Gram matrix. -/
private lemma gram_row {n L : ℕ} (r : Fin n → E3) (β ζ δ : ℝ) (hβ : 0 < β) (hζ : 0 < ζ)
    (hδ : 0 < δ) (hsep : IsSeparated r δ) (χ : Fin n × Fin L → E3 → ℝ)
    (hL2 : ∀ p, MemLp (χ p) 2) (hdec : ∀ I i, HasDecay (χ (I, i)) (r I) β ζ)
    (p : Fin n × Fin L) :
    ∑ q, |gram χ p q| ≤ L * (8 * Real.pi * β ^ 2 / ζ ^ 3) *
      (1 + 2 * (Nat.factorial 3 : ℝ) * (6 / (δ * (ζ / 2))) ^ 3) := by
  set Cg := 8 * Real.pi * β ^ 2 / ζ ^ 3 with hCg
  have hCg0 : 0 ≤ Cg := by positivity
  have h9 := (lemma_9 3 (by norm_num) δ hδ).1 n r hsep (ζ / 2) (by positivity) 0 le_rfl p.1
  simp only [mul_zero, zero_div, Real.exp_zero, mul_one] at h9
  have hfilter : Finset.univ.filter (fun J => J ≠ p.1 ∧ (0:ℝ) ≤ ‖r p.1 - r J‖) =
      Finset.univ.erase p.1 := by
    ext J
    simp
  rw [hfilter] at h9
  calc ∑ q, |gram χ p q| ≤ ∑ q : Fin n × Fin L, Cg * Real.exp (-(ζ / 2) * ‖r p.1 - r q.1‖) := by
        apply Finset.sum_le_sum
        intro q _
        have := gram_entry r β ζ hβ hζ χ hL2 hdec p q
        rw [Real.norm_eq_abs] at this
        exact this
    _ = (L : ℝ) * Cg * ∑ J : Fin n, Real.exp (-(ζ / 2) * ‖r p.1 - r J‖) := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun J _ => ?_)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ (L : ℝ) * Cg * (1 + 2 * (Nat.factorial 3 : ℝ) * (6 / (δ * (ζ / 2))) ^ 3) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p.1)]
        simp only [sub_self, norm_zero, mul_zero, Real.exp_zero]
        linarith

theorem solution (L : ℕ) (hL : 1 ≤ L) (ζ β δ A : ℝ) (hζ : 0 < ζ) (hβ : 0 < β) (hδ : 0 < δ)
    (hA : 0 < A) :
    ∃ β' ζ' : ℝ, 0 < β' ∧ 0 < ζ' ∧
      ∀ (n : ℕ) (r : Fin n → E3) (χ : Fin n × Fin L → E3 → ℝ),
        IsSeparated r δ → IsAtomicOrbitalSet r β ζ A χ →
        (∀ p, MemLp (lowdin χ p) 2) ∧
        (∀ p q, ∫ x, lowdin χ p x * lowdin χ q x = if p = q then 1 else 0) ∧
        (∀ (I : Fin n) (i : Fin L) (x : E3), x ∉ Set.range r →
          DifferentiableAt ℝ (lowdin χ (I, i)) x ∧
            ‖gradient (lowdin χ (I, i)) x‖ ≤ β' * ζ' * Real.exp (-ζ' * ‖x - r I‖)) := by
  set Cg := 8 * Real.pi * β ^ 2 / ζ ^ 3 with hCg
  have hCg0 : 0 < Cg := by positivity
  set C9 := 2 * (Nat.factorial 3 : ℝ) * (6 / (δ * (ζ / 2))) ^ 3 with hC9
  have hC90 : 0 ≤ C9 := by positivity
  set Bup := (L : ℝ) * Cg * (1 + C9) with hBup
  have hBup0 : 0 ≤ Bup := by positivity
  obtain ⟨ζt, βt, hζt, hβt, h15⟩ := lemma_15 (𝕜 := ℝ) 3 L (by norm_num) hL (ζ / 2) Cg δ A
    (max A Bup) (by positivity) hCg0 hδ hA (le_max_left _ _)
  set ζ₀ := min ζt ζ with hζ₀
  have hζ₀ : 0 < ζ₀ := lt_min hζt hζ
  set ζ' := ζ₀ / 2 with hζ'
  have hζ'0 : 0 < ζ' := by positivity
  set C9' := 2 * (Nat.factorial 3 : ℝ) * (6 / (δ * ζ')) ^ 3 with hC9'
  have hC9'0 : 0 ≤ C9' := by positivity
  set β' := (L : ℝ) ^ 2 * βt * β * ζ * (1 + C9') / ζ' with hβ'
  refine ⟨β', ζ', by positivity, hζ'0, ?_⟩
  intro n r χ hsep hAO
  obtain ⟨hL2, hnorm, hdec, hlow⟩ := hAO
  set S := gram χ with hS
  have hSherm : S.IsHermitian := gram_herm χ
  have hpos := eig_pos hSherm A hA hlow
  -- hypotheses of Lemma 15
  have hSdec : DecayBound r (ζ / 2) Cg S := by
    intro I J
    have h := blockFrob_le_of_entry S I J (Cg * Real.exp (-(ζ / 2) * ‖r I - r J‖))
      (by positivity) (fun i j => gram_entry r β ζ hβ hζ χ hL2 hdec (I, i) (J, j))
    calc blockFrob S I J ≤ (L : ℝ) * (Cg * Real.exp (-(ζ / 2) * ‖r I - r J‖)) := h
      _ = (L : ℝ) * Cg * Real.exp (-(ζ / 2) * ‖r I - r J‖) := by ring
  have hRay : ∀ v : Fin n × Fin L → ℝ,
      A * ∑ i, ‖v i‖ ^ 2 ≤ RCLike.re (star v ⬝ᵥ S.mulVec v) ∧
        RCLike.re (star v ⬝ᵥ S.mulVec v) ≤ max A Bup * ∑ i, ‖v i‖ ^ 2 := by
    intro v
    have hvv : ∑ i, ‖v i‖ ^ 2 = v ⬝ᵥ v := by
      simp only [dotProduct, Real.norm_eq_abs, sq, abs_mul_abs_self]
    rw [hvv, star_trivial, RCLike.re_to_real]
    refine ⟨hlow v, ?_⟩
    have hup : v ⬝ᵥ S.mulVec v ≤ Bup * (v ⬝ᵥ v) := by
      have hg := gersh (-S) (fun p q => by simp only [Matrix.neg_apply]; rw [hS, gram_symm])
        Bup (fun p => by
          simp only [Matrix.neg_apply, abs_neg]
          exact gram_row r β ζ δ hβ hζ hδ hsep χ hL2 hdec p) v
      have e1 : v ⬝ᵥ S.mulVec v = ∑ p, ∑ q, v p * S p q * v q := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
        ring
      have e2 : ∑ p, ∑ q, v p * (-S) p q * v q = -(∑ p, ∑ q, v p * S p q * v q) := by
        simp only [Matrix.neg_apply, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
        ring
      rw [e2] at hg
      have hvv2 : v ⬝ᵥ v = ∑ p, v p ^ 2 := by simp only [dotProduct, sq]
      rw [e1, hvv2]
      linarith
    have hvv0 : 0 ≤ v ⬝ᵥ v := by
      rw [← hvv]
      positivity
    calc v ⬝ᵥ S.mulVec v ≤ Bup * (v ⬝ᵥ v) := hup
      _ ≤ max A Bup * (v ⬝ᵥ v) := mul_le_mul_of_nonneg_right (le_max_right _ _) hvv0
  have hTdec := h15 n r hsep S hSherm hSdec hRay
  set T := invSqrt S with hT
  have hTST : T * S * T = 1 := TST_one hSherm hpos
  have hTsymm : ∀ a b, T a b = T b a := fun a b => invSqrt_symm hSherm a b
  refine ⟨?_, ?_, ?_⟩
  · -- square integrability
    intro p
    have : lowdin χ p = fun x => ∑ q, T q p * χ q x := rfl
    rw [this]
    exact memLp_finset_sum _ (fun q _ => (hL2 q).const_mul (T q p))
  · -- orthonormality
    intro p q
    have hint : ∀ a b, Integrable (fun x => χ a x * χ b x) := fun a b =>
      (hL2 a).integrable_mul (hL2 b)
    have e1 : (fun x => lowdin χ p x * lowdin χ q x) =
        fun x => ∑ a, ∑ b, (T a p * T b q) * (χ a x * χ b x) := by
      funext x
      simp only [lowdin, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      rw [hT]
      ring
    rw [e1, integral_finsetSum _ (fun a _ => integrable_finsetSum _
      (fun b _ => (hint a b).const_mul _))]
    have e2 : ∀ a, ∫ x, ∑ b, (T a p * T b q) * (χ a x * χ b x) =
        ∑ b, (T a p * T b q) * S a b := by
      intro a
      rw [integral_finsetSum _ (fun b _ => (hint a b).const_mul _)]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [integral_const_mul]
      rfl
    simp only [e2]
    have e3 : ∑ a, ∑ b, T a p * T b q * S a b = (T * S * T) p q := by
      simp only [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => ?_))
      rw [hTsymm a p]
      ring
    rw [e3, hTST, Matrix.one_apply]
  · -- gradient decay
    intro I i x hx
    have hxne : ∀ Q, x ≠ r Q := fun Q h => hx ⟨Q, h.symm⟩
    have hdiff : ∀ q : Fin n × Fin L, DifferentiableAt ℝ (χ q) x := fun q =>
      (hdec q.1 q.2 x (hxne q.1)).1
    have hfun : lowdin χ (I, i) = ∑ q, (fun y => T q (I, i) * χ q y) := by
      funext y
      simp only [lowdin, Finset.sum_apply]
      rfl
    have hdiffl : DifferentiableAt ℝ (lowdin χ (I, i)) x := by
      rw [hfun]
      exact DifferentiableAt.sum (fun q _ => (hdiff q).const_mul _)
    refine ⟨hdiffl, ?_⟩
    have hgradnorm : ∀ f : E3 → ℝ, ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
      intro f
      unfold gradient
      exact LinearIsometryEquiv.norm_map _ _
    rw [hgradnorm, hfun, fderiv_sum (fun q _ => (hdiff q).const_mul _)]
    have hterm : ∀ q : Fin n × Fin L, ‖fderiv ℝ (fun y => T q (I, i) * χ q y) x‖ ≤
        (L : ℝ) * βt * β * ζ * (Real.exp (-ζ' * ‖x - r I‖) * Real.exp (-ζ' * ‖r q.1 - r I‖)) := by
      intro q
      rw [fderiv_const_mul (hdiff q), norm_smul, ← hgradnorm]
      have hT1 : ‖T q (I, i)‖ ≤ (L : ℝ) * βt * Real.exp (-ζt * ‖r q.1 - r I‖) :=
        (entry_le_blockFrob T q.1 I q.2 i).trans (hTdec q.1 I)
      have hg1 : ‖gradient (χ q) x‖ ≤ β * ζ * Real.exp (-ζ * ‖x - r q.1‖) :=
        (hdec q.1 q.2 x (hxne q.1)).2
      have hexp : Real.exp (-ζt * ‖r q.1 - r I‖) * Real.exp (-ζ * ‖x - r q.1‖) ≤
          Real.exp (-ζ' * ‖x - r I‖) * Real.exp (-ζ' * ‖r q.1 - r I‖) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have htri : ‖x - r I‖ ≤ ‖x - r q.1‖ + ‖r q.1 - r I‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        have h1 : ζ₀ ≤ ζt := min_le_left _ _
        have h2 : ζ₀ ≤ ζ := min_le_right _ _
        have hn1 := norm_nonneg (r q.1 - r I)
        have hn2 := norm_nonneg (x - r q.1)
        rw [hζ']
        nlinarith
      calc ‖T q (I, i)‖ * ‖gradient (χ q) x‖
          ≤ ((L : ℝ) * βt * Real.exp (-ζt * ‖r q.1 - r I‖)) *
              (β * ζ * Real.exp (-ζ * ‖x - r q.1‖)) :=
            mul_le_mul hT1 hg1 (norm_nonneg _) (by positivity)
        _ = (L : ℝ) * βt * β * ζ *
              (Real.exp (-ζt * ‖r q.1 - r I‖) * Real.exp (-ζ * ‖x - r q.1‖)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)
    have h9 := (lemma_9 3 (by norm_num) δ hδ).1 n r hsep ζ' hζ'0 0 le_rfl I
    simp only [mul_zero, zero_div, Real.exp_zero, mul_one] at h9
    have hfilter : Finset.univ.filter (fun J => J ≠ I ∧ (0:ℝ) ≤ ‖r I - r J‖) =
        Finset.univ.erase I := by
      ext J
      simp
    rw [hfilter] at h9
    have hsumQ : ∑ Q : Fin n, Real.exp (-ζ' * ‖r Q - r I‖) ≤ 1 + C9' := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ I)]
      simp only [sub_self, norm_zero, mul_zero, Real.exp_zero]
      have : ∑ Q ∈ Finset.univ.erase I, Real.exp (-ζ' * ‖r Q - r I‖) =
          ∑ Q ∈ Finset.univ.erase I, Real.exp (-ζ' * ‖r I - r Q‖) :=
        Finset.sum_congr rfl (fun Q _ => by rw [norm_sub_rev])
      rw [this]
      linarith
    calc ‖∑ q, fderiv ℝ (fun y => T q (I, i) * χ q y) x‖
        ≤ ∑ q, ‖fderiv ℝ (fun y => T q (I, i) * χ q y) x‖ := norm_sum_le _ _
      _ ≤ ∑ q : Fin n × Fin L, (L : ℝ) * βt * β * ζ *
            (Real.exp (-ζ' * ‖x - r I‖) * Real.exp (-ζ' * ‖r q.1 - r I‖)) :=
          Finset.sum_le_sum (fun q _ => hterm q)
      _ = (L : ℝ) * βt * β * ζ * Real.exp (-ζ' * ‖x - r I‖) *
            ((L : ℝ) * ∑ Q : Fin n, Real.exp (-ζ' * ‖r Q - r I‖)) := by
          rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun Q _ => ?_)
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ (L : ℝ) * βt * β * ζ * Real.exp (-ζ' * ‖x - r I‖) * ((L : ℝ) * (1 + C9')) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hsumQ (by positivity)
      _ = β' * ζ' * Real.exp (-ζ' * ‖x - r I‖) := by
          rw [hβ']
          field_simp
