-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.quantum_one_pca_const
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:00:16.890913+00:00
-- url     : https://prove2.me/submissions/47610949-fcfc-4dd0-8041-0ab58e57f4c1

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
import Definitions.hex_f2.hex_a7.Def_QuantumOnePCA369_PauliPCA_Protocol
import Definitions.hex_9f.hex_73.Def_QuantumOnePCA369_PauliPCA_SubspacePruning
import Theorems.hex_2d.hex_ac.Thm_QuantumOnePCA369_PauliPCA_algorithm4_success_const
import Theorems.hex_b3.hex_6d.Thm_QuantumOnePCA369_PauliPCA_algorithm4_copies
import Theorems.hex_21.hex_a1.Thm_QuantumOnePCA369_PauliPCA_algorithm4_output_unit
import Theorems.hex_d1.hex_f7.Thm_QuantumOnePCA369_PauliPCA_algorithm4_time
open scoped ComplexOrder
open scoped InnerProductSpace
open Matrix
namespace QuantumOnePCA369.PauliPCA.MainAux
open QuantumOnePCA369.PauliPCA
variable {ι : Type} [Fintype ι] [DecidableEq ι]
lemma braket_eq_inner (a b : ι → ℂ) :
    braket a b = ⟪(WithLp.toLp 2 a : EuclideanSpace ℂ ι), WithLp.toLp 2 b⟫_ℂ := by
  rw [braket, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]
lemma braket_sum (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (u v : ι → ℂ) :
    braket u v = ∑ i, star (braket (⇑(b i)) u) * braket (⇑(b i)) v := by
  rw [braket_eq_inner, ← b.sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [braket_eq_inner, braket_eq_inner]
  congr 1
  rw [← inner_conj_symm]
  rfl
lemma braket_mulVec_herm (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (u v : ι → ℂ) :
    braket u (A.mulVec v) = braket (A.mulVec u) v := by
  simp only [braket]
  change star u ⬝ᵥ (A *ᵥ v) = star (A *ᵥ u) ⬝ᵥ v
  rw [Matrix.star_mulVec, hA.eq, Matrix.dotProduct_mulVec]
lemma braket_self_re (u : ι → ℂ) : (braket u u).re = normSq2 u := by
  simp [braket, normSq2, Complex.re_sum, Complex.normSq_apply, mul_comm]
lemma braket_smul_right (u v : ι → ℂ) (c : ℂ) : braket u (c • v) = c * braket u v := by
  simp [braket, Finset.mul_sum, mul_left_comm]
lemma braket_smul_left (u v : ι → ℂ) (c : ℂ) : braket (c • u) v = star c * braket u v := by
  simp [braket, Finset.mul_sum, mul_assoc]
lemma braket_rsmul_left (u v : ι → ℂ) (r : ℝ) : braket (r • u) v = (r : ℂ) * braket u v := by
  simp [braket, Finset.mul_sum, mul_assoc, Complex.real_smul]
theorem gap_of_sorted (ρ : Matrix ι ι ℂ) (hH : ρ.IsHermitian) (h2 : 1 < Fintype.card ι)
    (ψ : ι → ℂ) (hψ : ψ ≠ 0) (lam : ℝ) (heig : ρ.mulVec ψ = (lam : ℂ) • ψ)
    (h0 : sortedEig hH 0 = lam) (h1 : sortedEig hH 1 < lam) (w : ι → ℂ) (hw : braket ψ w = 0) :
    (braket w (ρ.mulVec w)).re ≤ sortedEig hH 1 * normSq2 w := by
  set b := hH.eigenvectorBasis
  set E : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  have hpos : 0 < Fintype.card ι := by omega
  set i0 : ι := E ⟨0, hpos⟩
  have he : ∀ i, hH.eigenvalues i = hH.eigenvalues₀ (E.symm i) := fun i => rfl
  have hs1 : sortedEig hH 1 = hH.eigenvalues₀ ⟨1, h2⟩ := by simp [sortedEig, h2]
  have hs0 : sortedEig hH 0 = hH.eigenvalues₀ ⟨0, hpos⟩ := by simp [sortedEig, hpos]
  have hle : ∀ i, i ≠ i0 → hH.eigenvalues i ≤ sortedEig hH 1 := by
    intro i hi
    rw [he, hs1]
    apply hH.eigenvalues₀_antitone
    have : E.symm i ≠ ⟨0, hpos⟩ := by
      intro h; apply hi; have := congrArg E h; simpa [i0] using this
    show (1 : ℕ) ≤ (E.symm i).val
    rcases Nat.eq_zero_or_pos (E.symm i).val with h | h
    · exact absurd (Fin.ext h) this
    · exact h
  set c : (ι → ℂ) → ι → ℂ := fun u i => braket (⇑(b i)) u
  have hc_mul : ∀ u i, c (ρ.mulVec u) i = (hH.eigenvalues i : ℂ) * c u i := by
    intro u i
    simp only [c]
    rw [braket_mulVec_herm ρ hH, hH.mulVec_eigenvectorBasis, braket_rsmul_left]
  have hcψ : ∀ i, i ≠ i0 → c ψ i = 0 := by
    intro i hi
    have h := hc_mul ψ i
    rw [heig] at h
    simp only [c, braket_smul_right] at h
    have hne : (hH.eigenvalues i : ℂ) ≠ (lam : ℂ) := by
      have := hle i hi
      exact_mod_cast (show hH.eigenvalues i ≠ lam by linarith)
    have : ((lam : ℂ) - hH.eigenvalues i) * c ψ i = 0 := by
      simp only [c]; rw [sub_mul, h]; ring
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd (sub_eq_zero.mp h').symm hne
    · exact h'
  have hψ0 : c ψ i0 ≠ 0 := by
    intro h0'
    apply hψ
    have hn : normSq2 ψ = 0 := by
      rw [← braket_self_re, braket_sum b]
      rw [Finset.sum_eq_zero]
      · simp
      intro i _
      by_cases hi : i = i0
      · subst hi; simp only [c] at h0'; rw [h0']; simp
      · have := hcψ i hi; simp only [c] at this; rw [this]; simp
    funext j
    have : Complex.normSq (ψ j) = 0 := by
      have hnn : ∀ k ∈ Finset.univ, 0 ≤ Complex.normSq (ψ k) := fun k _ => Complex.normSq_nonneg _
      exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hn j (Finset.mem_univ _)
    simpa using this
  have hw0 : c w i0 = 0 := by
    have h := hw
    rw [braket_sum b] at h
    rw [Finset.sum_eq_single i0] at h
    · rcases mul_eq_zero.mp h with h' | h'
      · exact absurd (star_eq_zero.mp h') hψ0
      · exact h'
    · intro i _ hi
      have := hcψ i hi; simp only [c] at this; rw [this]; simp
    · simp
  have hq : braket w (ρ.mulVec w) = ∑ i, (hH.eigenvalues i : ℂ) * (Complex.normSq (c w i) : ℂ) := by
    rw [braket_sum b]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hc_mul w i
    simp only [c] at this ⊢
    rw [this, Complex.normSq_eq_conj_mul_self]
    simp [mul_comm, mul_left_comm]
  have hn : normSq2 w = ∑ i, Complex.normSq (c w i) := by
    rw [← braket_self_re, braket_sum b, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := Complex.normSq_eq_conj_mul_self (z := c w i)
    simp only [c] at this ⊢
    rw [show star (braket (⇑(b i)) w) = (starRingEnd ℂ) (braket (⇑(b i)) w) from rfl, ← this,
      Complex.ofReal_re]
  rw [hq, hn, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Complex.ofReal_mul, Complex.ofReal_re]
  by_cases hi : i = i0
  · subst hi; rw [hw0]; simp
  · exact mul_le_mul_of_nonneg_right (hle i hi) (Complex.normSq_nonneg _)
lemma eig0_nonneg_le_one {n : ℕ} (ρ : Matrix (Bits n) (Bits n) ℂ) (hρ : IsDensity ρ)
    (i : Fin (Fintype.card (Bits n))) :
    0 ≤ hρ.1.isHermitian.eigenvalues₀ i ∧ hρ.1.isHermitian.eigenvalues₀ i ≤ 1 := by
  set hH := hρ.1.isHermitian
  set E : Fin (Fintype.card (Bits n)) ≃ Bits n := Fintype.equivOfCardEq (Fintype.card_fin _)
  have he : ∀ j, hH.eigenvalues j = hH.eigenvalues₀ (E.symm j) := fun j => rfl
  have hnn : ∀ j, 0 ≤ hH.eigenvalues j := fun j => hρ.1.eigenvalues_nonneg j
  have hi : hH.eigenvalues₀ i = hH.eigenvalues (E i) := by rw [he]; simp
  have htr : ∑ j, hH.eigenvalues j = 1 := by
    have h := hH.trace_eq_sum_eigenvalues
    rw [hρ.2] at h
    have := congrArg Complex.re h
    simpa [Complex.re_sum] using this.symm
  refine ⟨hi ▸ hnn _, ?_⟩
  rw [hi, ← htr]
  exact Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ _)
lemma polylogL_ge_one (n : ℕ) (Δ η ε : ℝ) (hn : 1 ≤ n) (hΔ : 0 < Δ) (hη : 0 < η) (hε : 0 < ε) :
    1 ≤ polylogL n Δ η ε := by
  unfold polylogL
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have a1 : 0 ≤ Real.log (2 + 1 / ε) := Real.log_nonneg (by have := one_div_pos.mpr hε; linarith)
  have a2 : 0 ≤ Real.log (2 + 1 / Δ) := Real.log_nonneg (by have := one_div_pos.mpr hΔ; linarith)
  have a3 : 0 ≤ Real.log (2 + η) := Real.log_nonneg (by linarith)
  linarith
lemma confD_nonneg (δ : ℝ) (hδ : 0 < δ) : 0 ≤ confD δ := by
  unfold confD
  exact Real.log_nonneg (by have := one_div_pos.mpr hδ; linarith)
lemma rpow_mono_exp {x a b : ℝ} (hx : 1 ≤ x) (hab : a ≤ b) : x ^ a ≤ x ^ b :=
  Real.rpow_le_rpow_of_exponent_le hx hab
lemma scale_le {C C' X X' : ℝ} (hC : C ≤ C') (hC' : 0 ≤ C') (hX : 0 ≤ X) (hXX : X ≤ X') :
    C * X ≤ C' * X' := by
  calc C * X ≤ C' * X := mul_le_mul_of_nonneg_right hC hX
    _ ≤ C' * X' := mul_le_mul_of_nonneg_left hXX hC'
end QuantumOnePCA369.PauliPCA.MainAux
open QuantumOnePCA369.PauliPCA QuantumOnePCA369.PauliPCA.MainAux in
theorem solution :
    ∃ CM C₀ C a : ℝ, ∀ (ch : SpectralChooser) (n : ℕ) (ρ : Matrix (Bits n) (Bits n) ℂ)
      (hρ : IsDensity ρ) (ψ : Bits n → ℂ) (ε δ : ℝ),
      let lam := sortedEig hρ.1.isHermitian 0
      let lam₂ := sortedEig hρ.1.isHermitian 1
      let Δ := lam - lam₂
      let η := max (1 - lam) ε
      let P := alg4 ch CM n Δ η ε δ
      1 ≤ n → lam₂ < lam → normSq2 ψ = 1 → ρ.mulVec ψ = (lam : ℂ) • ψ → 0 < ε → 0 < δ →
      P.copies ≤ ⌈C * 2 ^ n * η ^ 2 / (Δ ^ 3 * ε ^ 3) * polylogL n Δ η ε ^ a * confD δ⌉₊ ∧
        (∀ (r : P.Rand) (y : P.Copy → Bits n),
          (P.runTime r y : ℝ) ≤
              C * ⌈(2 : ℝ) ^ n / ε * (η / (Δ * ε)) ^ a * polylogL n Δ η ε ^ a * confD δ⌉₊ ∧
            normSq2 (P.output r y).toVec = 1) ∧
        1 - δ ≤ P.prob ρ (fun r y => 1 - C₀ * ε ≤ Complex.normSq (braket (P.output r y).toVec ψ)) := by
  obtain ⟨CM, C₀, hS⟩ := algorithm4_success_const
  obtain ⟨C1, a1, h1c⟩ := algorithm4_copies CM
  obtain ⟨C2, a2, h2⟩ := algorithm4_time CM
  refine ⟨CM, C₀, max (max C1 C2) 1, max (max a1 (a2 + 1)) 1, ?_⟩
  intro ch n ρ hρ ψ ε δ lam lam₂ Δ η P hn hgap hψ heig hε hδ
  have hcard : 1 < Fintype.card (Bits n) := by
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact Nat.one_lt_two_pow (by omega)
  have hpos : 0 < Fintype.card (Bits n) := by omega
  have hlam1 : lam ≤ 1 := by
    show sortedEig _ 0 ≤ 1
    simp only [sortedEig, hpos, dite_true]
    exact (eig0_nonneg_le_one ρ hρ _).2
  have hlam2 : 0 ≤ lam₂ := by
    show 0 ≤ sortedEig _ 1
    simp only [sortedEig, hcard, dite_true]
    exact (eig0_nonneg_le_one ρ hρ _).1
  have hΔ : 0 < Δ := by show 0 < lam - lam₂; linarith
  have hΔ1 : Δ ≤ 1 := by show lam - lam₂ ≤ 1; linarith
  have hεη : ε ≤ η := le_max_right _ _
  have hη : 0 < η := lt_of_lt_of_le hε hεη
  have hψ0 : ψ ≠ 0 := by
    intro h; rw [h] at hψ; simp [normSq2] at hψ
  have hg : ∀ w : Bits n → ℂ, braket ψ w = 0 →
      (braket w (ρ.mulVec w)).re ≤ (lam - Δ) * normSq2 w := by
    intro w hw
    have := gap_of_sorted ρ hρ.1.isHermitian hcard ψ hψ0 lam heig rfl hgap w hw
    have e : lam - Δ = lam₂ := by show lam - (lam - lam₂) = lam₂; ring
    rw [e]; exact this
  have hprob := hS ch n ρ ψ lam Δ η ε δ hn hρ hψ heig (by
      show 1 - max (1 - lam) ε ≤ lam
      have := le_max_left (1 - lam) ε; linarith) hg hΔ hη hε hεη hδ
  have hcop := h1c ch n Δ η ε δ hn hΔ hΔ1 hη hε hεη hδ
  have hunit := algorithm4_output_unit ch CM n Δ η ε δ hn hΔ hη hε
  have hL := polylogL_ge_one n Δ η ε hn hΔ hη hε
  have hD := confD_nonneg δ hδ
  have hC1 : max C1 0 ≤ max (max C1 C2) 1 := by
    apply max_le
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans zero_le_one (le_max_right _ _)
  have hC2 : max C2 0 ≤ max (max C1 C2) 1 := by
    apply max_le
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_trans zero_le_one (le_max_right _ _)
  have hCpos : (0 : ℝ) ≤ max (max C1 C2) 1 := le_trans zero_le_one (le_max_right _ _)
  set A := max (max a1 (a2 + 1)) 1 with hA
  have hbase : 1 ≤ η / (Δ * ε) := by
    rw [le_div_iff₀ (mul_pos hΔ hε)]
    nlinarith
  refine ⟨?_, ?_, hprob⟩
  · 
    refine le_trans hcop (Nat.ceil_mono ?_)
    have hX : 0 ≤ (2 : ℝ) ^ n * η ^ 2 / (Δ ^ 3 * ε ^ 3) := by positivity
    have hLa : polylogL n Δ η ε ^ a1 ≤ polylogL n Δ η ε ^ A :=
      rpow_mono_exp hL (le_trans (le_max_left _ _) (le_max_left _ _))
    have hLa0 : 0 ≤ polylogL n Δ η ε ^ a1 := Real.rpow_nonneg (by linarith) _
    have key : C1 * ((2 : ℝ) ^ n * η ^ 2 / (Δ ^ 3 * ε ^ 3) * polylogL n Δ η ε ^ a1 * confD δ) ≤
        max (max C1 C2) 1 * ((2 : ℝ) ^ n * η ^ 2 / (Δ ^ 3 * ε ^ 3) * polylogL n Δ η ε ^ A * confD δ) := by
      apply scale_le (le_trans (le_max_left _ _) hC1) hCpos (by positivity)
      gcongr
    calc C1 * 2 ^ n * η ^ 2 / (Δ ^ 3 * ε ^ 3) * polylogL n Δ η ε ^ a1 * confD δ
        = C1 * ((2 : ℝ) ^ n * η ^ 2 / (Δ ^ 3 * ε ^ 3) * polylogL n Δ η ε ^ a1 * confD δ) := by ring
      _ ≤ _ := key
      _ = max (max C1 C2) 1 * 2 ^ n * η ^ 2 / (Δ ^ 3 * ε ^ 3) * polylogL n Δ η ε ^ A * confD δ := by ring
  · intro r y
    refine ⟨?_, hunit r y⟩
    have ht := h2 ch n Δ η ε δ hn hΔ hΔ1 hε hεη hδ r y
    refine le_trans ht ?_
    have hin : (2 : ℝ) ^ n / (Δ * ε) * (η / (Δ * ε)) ^ a2 * polylogL n Δ η ε ^ a2 * confD δ ≤
        (2 : ℝ) ^ n / ε * (η / (Δ * ε)) ^ A * polylogL n Δ η ε ^ A * confD δ := by
      have e1 : (2 : ℝ) ^ n / (Δ * ε) = (2 : ℝ) ^ n / ε * (1 / Δ) := by field_simp
      have h1D : 1 / Δ ≤ η / (Δ * ε) := by
        rw [div_le_div_iff₀ hΔ (mul_pos hΔ hε)]; nlinarith
      have hb0 : 0 ≤ (η / (Δ * ε)) ^ a2 := Real.rpow_nonneg (by linarith) _
      have hp : (1 / Δ) * (η / (Δ * ε)) ^ a2 ≤ (η / (Δ * ε)) ^ A := by
        calc (1 / Δ) * (η / (Δ * ε)) ^ a2 ≤ (η / (Δ * ε)) ^ (1 : ℝ) * (η / (Δ * ε)) ^ a2 := by
              rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right h1D hb0
          _ = (η / (Δ * ε)) ^ (1 + a2) := by rw [Real.rpow_add (by linarith)]
          _ ≤ (η / (Δ * ε)) ^ A := rpow_mono_exp hbase (by
              have := le_max_right a1 (a2 + 1)
              have := le_max_left (max a1 (a2 + 1)) 1
              linarith)
      have hLa : polylogL n Δ η ε ^ a2 ≤ polylogL n Δ η ε ^ A :=
        rpow_mono_exp hL (by
          have := le_max_right a1 (a2 + 1)
          have := le_max_left (max a1 (a2 + 1)) 1
          linarith)
      have hLa0 : 0 ≤ polylogL n Δ η ε ^ a2 := Real.rpow_nonneg (by linarith) _
      have h2n : (0 : ℝ) ≤ 2 ^ n / ε := by positivity
      rw [e1]
      calc (2 : ℝ) ^ n / ε * (1 / Δ) * (η / (Δ * ε)) ^ a2 * polylogL n Δ η ε ^ a2 * confD δ
          = (2 : ℝ) ^ n / ε * ((1 / Δ) * (η / (Δ * ε)) ^ a2) * polylogL n Δ η ε ^ a2 * confD δ := by
            ring
        _ ≤ (2 : ℝ) ^ n / ε * (η / (Δ * ε)) ^ A * polylogL n Δ η ε ^ A * confD δ := by gcongr
    have hc := Nat.ceil_mono hin
    have hc' : (⌈(2 : ℝ) ^ n / (Δ * ε) * (η / (Δ * ε)) ^ a2 * polylogL n Δ η ε ^ a2 * confD δ⌉₊ : ℝ) ≤
        ⌈(2 : ℝ) ^ n / ε * (η / (Δ * ε)) ^ A * polylogL n Δ η ε ^ A * confD δ⌉₊ := by
      exact_mod_cast hc
    exact scale_le (le_trans (le_max_left _ _) hC2) hCpos (Nat.cast_nonneg _) hc'
