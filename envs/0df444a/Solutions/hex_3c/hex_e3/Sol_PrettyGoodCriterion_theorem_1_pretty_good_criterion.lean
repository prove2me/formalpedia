-- Prove2me | solution 1 for PrettyGoodCriterion.theorem_1_pretty_good_criterion
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:56:49.320404+00:00
-- url     : https://prove2.me/submissions/ebf6ab33-a798-42b6-9cfd-597cdac08dc3

import Mathlib
import Definitions.hex_9d.hex_de.Def_PrettyGoodCriterion_rateFunction
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_2c.hex_72.Def_PrettyGoodCriterion_holevoUniform
import Definitions.hex_77.hex_eb.Def_PrettyGoodCriterion_pgmError
import Definitions.hex_79.hex_57.Def_PrettyGoodCriterion_OutputSymmetric
import Theorems.hex_f2.hex_8d.Thm_PrettyGoodCriterion_theorem_7
import Theorems.hex_96.hex_4b.Thm_PrettyGoodCriterion_corollary_18

open scoped ComplexOrder

open PrettyGoodCriterion

namespace T1

open Matrix

lemma wordState_psd {A D : Type} [Fintype D] [DecidableEq D] (S : A → Matrix D D ℂ)
    (hS : ∀ a, (S a).PosSemidef) : ∀ (n : ℕ) (u : Fin n → A), (HolevoCQ.wordState S n u).PosSemidef := by
  intro n
  induction n with
  | zero =>
    intro u
    have h : HolevoCQ.wordState S 0 u = 1 := by
      ext i j
      have : i = j := Subsingleton.elim _ _
      subst this
      simp [HolevoCQ.wordState]
    rw [h]; exact PosSemidef.one
  | succ n ih =>
    intro u
    have h : HolevoCQ.wordState S (n + 1) u =
        (Matrix.kroneckerMap (· * ·) (HolevoCQ.wordState S n (fun l => u (Fin.castSucc l)))
          (S (u (Fin.last n)))).submatrix
          (fun a : Fin (n + 1) → D => ((fun l => a (Fin.castSucc l)), a (Fin.last n)))
          (fun a : Fin (n + 1) → D => ((fun l => a (Fin.castSucc l)), a (Fin.last n))) := by
      ext a b
      simp [HolevoCQ.wordState, Matrix.kroneckerMap_apply, Fin.prod_univ_castSucc]
    rw [h]
    exact ((ih _).kronecker (hS _)).submatrix _

lemma wordState_trace {A D : Type} [Fintype D] (S : A → Matrix D D ℂ)
    (hS : ∀ a, (S a).trace = 1) (n : ℕ) (u : Fin n → A) : (HolevoCQ.wordState S n u).trace = 1 := by
  unfold Matrix.trace
  simp only [Matrix.diag, HolevoCQ.wordState, Matrix.of_apply]
  rw [← Fintype.prod_sum (fun l d => S (u l) d d)]
  apply Finset.prod_eq_one
  intro l _
  exact hS (u l)

lemma trace_mul_psd_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  have hspec := hB.1.spectral_theorem
  set U := hB.1.eigenvectorUnitary with hU
  set lam := hB.1.eigenvalues with hlam
  have e0 : (A * B).trace = (star (U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ) *
      diagonal (RCLike.ofReal ∘ lam)).trace := by
    conv_lhs => rw [hspec]
    rw [Unitary.conjStarAlgAut_apply]
    rw [show A * ((U : Matrix ι ι ℂ) * diagonal (RCLike.ofReal ∘ lam) * star (U : Matrix ι ι ℂ)) =
      (A * ((U : Matrix ι ι ℂ) * diagonal (RCLike.ofReal ∘ lam))) * star (U : Matrix ι ι ℂ) by
        simp only [Matrix.mul_assoc]]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have e1 : (A * B).trace = ∑ k, ((lam k : ℝ) : ℂ) *
      (star (fun i => (U : Matrix ι ι ℂ) i k) ⬝ᵥ (A *ᵥ (fun i => (U : Matrix ι ι ℂ) i k))) := by
    rw [e0]
    unfold Matrix.trace
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.diag, Matrix.mul_diagonal, Function.comp_apply]
    simp only [dotProduct, mulVec, Matrix.mul_apply, Matrix.star_apply, Pi.star_apply,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hc : (RCLike.ofReal (lam k) : ℂ) = ((lam k : ℝ) : ℂ) := rfl
    rw [hc]
    simp only [RCLike.star_def]
    ring
  rw [e1, Complex.re_sum]
  apply Finset.sum_nonneg
  intro k _
  rw [Complex.re_ofReal_mul]
  exact mul_nonneg (hB.eigenvalues_nonneg k) (hA.re_dotProduct_nonneg _)

lemma invSqrt_herm {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    (invSqrt A).IsHermitian := by
  unfold invSqrt
  exact (cfc_predicate (fun t : ℝ => (Real.sqrt t)⁻¹) A : IsSelfAdjoint _)


lemma one_sub_proj_psd {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (hH : A.IsHermitian) :
    (1 - invSqrt A * A * invSqrt A).PosSemidef := by
  have hS : invSqrt A = hH.cfc (fun t : ℝ => (Real.sqrt t)⁻¹) := by
    unfold invSqrt; exact hH.cfc_eq _
  set U := hH.eigenvectorUnitary with hU
  set lam := hH.eigenvalues with hlam
  have hspec : A = (U : Matrix ι ι ℂ) * diagonal (fun i => ((lam i : ℝ) : ℂ)) * star (U : Matrix ι ι ℂ) := by
    conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]; rfl
  have hS' : invSqrt A = (U : Matrix ι ι ℂ) *
      diagonal (fun i => (((Real.sqrt (lam i))⁻¹ : ℝ) : ℂ)) * star (U : Matrix ι ι ℂ) := by
    rw [hS]; unfold Matrix.IsHermitian.cfc; rw [Unitary.conjStarAlgAut_apply]; rfl
  have hUU : star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) = 1 := Unitary.coe_star_mul_self U
  have hUU' : (U : Matrix ι ι ℂ) * star (U : Matrix ι ι ℂ) = 1 := Unitary.coe_mul_star_self U
  set d : ι → ℝ := fun i => 1 - (Real.sqrt (lam i))⁻¹ * lam i * (Real.sqrt (lam i))⁻¹ with hd
  have hd0 : ∀ i, 0 ≤ d i := by
    intro i
    rw [hd]; simp only []
    rcases lt_trichotomy (lam i) 0 with h | h | h
    · rw [Real.sqrt_eq_zero'.mpr h.le]; simp
    · rw [h]; simp
    · have hs : Real.sqrt (lam i) * Real.sqrt (lam i) = lam i := Real.mul_self_sqrt h.le
      have hne : Real.sqrt (lam i) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
      have : (Real.sqrt (lam i))⁻¹ * lam i * (Real.sqrt (lam i))⁻¹ = 1 := by
        have e : (Real.sqrt (lam i))⁻¹ * lam i * (Real.sqrt (lam i))⁻¹ =
            lam i / (Real.sqrt (lam i) * Real.sqrt (lam i)) := by field_simp
        rw [e, hs, div_self h.ne']
      rw [this]; simp
  have heq : 1 - invSqrt A * A * invSqrt A =
      (U : Matrix ι ι ℂ) * diagonal (fun i => ((d i : ℝ) : ℂ)) * star (U : Matrix ι ι ℂ) := by
    rw [hS']
    conv_lhs => rw [hspec]
    have e : (U : Matrix ι ι ℂ) * diagonal (fun i => (((Real.sqrt (lam i))⁻¹ : ℝ) : ℂ)) *
        star (U : Matrix ι ι ℂ) * ((U : Matrix ι ι ℂ) * diagonal (fun i => ((lam i : ℝ) : ℂ)) *
        star (U : Matrix ι ι ℂ)) * ((U : Matrix ι ι ℂ) *
        diagonal (fun i => (((Real.sqrt (lam i))⁻¹ : ℝ) : ℂ)) * star (U : Matrix ι ι ℂ)) =
        (U : Matrix ι ι ℂ) * (diagonal (fun i => (((Real.sqrt (lam i))⁻¹ : ℝ) : ℂ)) *
          diagonal (fun i => ((lam i : ℝ) : ℂ)) *
          diagonal (fun i => (((Real.sqrt (lam i))⁻¹ : ℝ) : ℂ))) * star (U : Matrix ι ι ℂ) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star (U : Matrix ι ι ℂ)) (U : Matrix ι ι ℂ), hUU, Matrix.one_mul,
        ← Matrix.mul_assoc (star (U : Matrix ι ι ℂ)) (U : Matrix ι ι ℂ), hUU, Matrix.one_mul]
    rw [e]
    conv_lhs => rw [← hUU']
    rw [show (U : Matrix ι ι ℂ) * star (U : Matrix ι ι ℂ) = (U : Matrix ι ι ℂ) * 1 * star (U : Matrix ι ι ℂ)
      by rw [Matrix.mul_one], ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq, hd]
      push_cast; ring
    · simp [Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
  rw [heq]
  have hD : (diagonal (fun i => ((d i : ℝ) : ℂ))).PosSemidef :=
    Matrix.PosSemidef.diagonal (fun i => Complex.zero_le_real.mpr (hd0 i))
  have := hD.mul_mul_conjTranspose_same (U : Matrix ι ι ℂ)
  rwa [Matrix.star_eq_conjTranspose]

end T1

/-- **Theorem 1 (The pretty good criterion)**, Alrabiah–Guruswami, *Binary code rate bounds via
classical–quantum channels*, arXiv:2608.09347 (held version), p.2 (PDF 4); proof §3,
pp.21–23 (PDF 23–25).

Fix `δ ∈ (0, 1/2)` and a finite-dimensional binary-input output-symmetric cq channel with output
density matrices `σ₀, σ₁`. If `p_e(σ₀, σ₁) < δ`, then every binary code `𝒞 ⊆ {0,1}ⁿ` with
`d_min(𝒞) ⩾ δn` satisfies `R(𝒞) ⩽ χ(σ₀, σ₁) + O(n^{−1/2})` (2), the implicit constant depending
only on `δ` and the channel; and `R₂(δ) ⩽ χ(σ₀, σ₁)` (3).

**Formalization Note.** `O(n^{−1/2})` is `K/√n` with one constant `K` chosen after `δ, σ₀, σ₁`
and before `n` and `𝒞`; the bound holds for every `n` and every code with `|𝒞| ⩾ 2` (the paper's
standing assumption, p.14, which forces `n ⩾ 1`). `d_min(𝒞) ⩾ δn` is `BeatingGV42.MinDistAtLeast C (δ * n)`.
`R₂` is the real limit superior `rateFunction` of (1). -/
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι]
    (σ : Fin 2 → Matrix ι ι ℂ) (hσ : ∀ b, QAlgorithms.IsDensityMatrix (σ b)) (hsym : OutputSymmetric σ)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hpe : pgmBitErrorUniform σ < δ) :
    (∃ K : ℝ, ∀ (n : ℕ) (C : Finset (Fin n → Fin 2)), 2 ≤ C.card →
        BeatingGV42.MinDistAtLeast C (δ * n) → rate C ≤ holevoUniform σ + K / Real.sqrt n) ∧
      rateFunction δ ≤ holevoUniform σ := by
  classical
  obtain ⟨L, hL1, -, h7⟩ := theorem_7 σ hσ hsym
  obtain ⟨κ, hκ, hκC⟩ := (corollary_18 σ hσ hsym δ hδ0).2 hpe
  -- completing the PGM of a code to a decoder
  have hdec : ∀ (n : ℕ) (C : Finset (Fin n → Fin 2)), 2 ≤ C.card →
      ∃ D : C → Matrix (Fin n → ι) (Fin n → ι) ℂ, (∀ c, (D c).PosSemidef) ∧ ∑ c, D c = 1 ∧
        pgmBlockSuccess σ C ≤ decoderSuccess σ C D := by
    intro n C hC
    have hCpos : (0 : ℝ) < C.card := by exact_mod_cast (show 0 < C.card by omega)
    set q : ℝ := ((C.card : ℝ))⁻¹ with hq
    have hq0 : 0 ≤ q := by rw [hq]; positivity
    set Sb := HolevoCQ.avgState (codeStates σ C) (codePrior C) with hSb
    set S := invSqrt Sb with hSdef
    have hpsd : ∀ c : C, (HolevoCQ.wordState σ n c.1).PosSemidef :=
      fun c => T1.wordState_psd σ (fun b => (hσ b).1) n c.1
    have hSH : S.IsHermitian := T1.invSqrt_herm Sb
    have hMpsd : ∀ ch : C, (codePGM σ C ch).PosSemidef := by
      intro ch
      unfold codePGM pgm
      apply Matrix.PosSemidef.smul _ (by
        show (0 : ℂ) ≤ ((codePrior C ch : ℝ) : ℂ)
        exact Complex.zero_le_real.mpr (by unfold codePrior; positivity))
      have := (hpsd ch).mul_mul_conjTranspose_same S
      rw [hSH.eq] at this
      exact this
    have hsumM : ∑ ch : C, codePGM σ C ch = S * Sb * S := by
      unfold codePGM pgm
      rw [hSb]
      unfold HolevoCQ.avgState
      rw [Matrix.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ch _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul]
      rfl
    have hSbH : Sb.IsHermitian := by
      have hSbpsd : Sb.PosSemidef := by
        rw [hSb]; unfold HolevoCQ.avgState
        exact Matrix.posSemidef_sum _ (fun c _ => (hpsd c).smul
          (Complex.zero_le_real.mpr (by unfold codePrior; positivity)))
      exact hSbpsd.1
    have hRpsd : (1 - ∑ ch : C, codePGM σ C ch).PosSemidef := by
      rw [hsumM, hSdef]; exact T1.one_sub_proj_psd Sb hSbH
    refine ⟨fun c => codePGM σ C c + ((q : ℝ) : ℂ) • (1 - ∑ ch : C, codePGM σ C ch), ?_, ?_, ?_⟩
    · intro c
      exact (hMpsd c).add (hRpsd.smul (Complex.zero_le_real.mpr hq0))
    · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, ← Nat.cast_smul_eq_nsmul ℂ,
        smul_smul]
      have : ((C.card : ℂ)) * ((q : ℝ) : ℂ) = 1 := by
        rw [hq]; push_cast; field_simp
      rw [this, one_smul, add_sub_cancel]
    · unfold pgmBlockSuccess decoderSuccess
      apply Finset.sum_le_sum
      intro c _
      apply mul_le_mul_of_nonneg_left _ hq0
      rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
      have : 0 ≤ (HolevoCQ.wordState σ n c.1 * (((q : ℝ) : ℂ) • (1 - ∑ ch : C, codePGM σ C ch))).trace.re := by
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
        exact mul_nonneg hq0 (T1.trace_mul_psd_nonneg (hpsd c) hRpsd)
      linarith
  -- choosing the constant
  have hL0 : 0 < L := by linarith
  have hlim : Filter.Tendsto (fun K : ℝ => (2 : ℝ) ^ (-(K / 2)) + 4 * Real.exp (-(K ^ 2 / (16 * L ^ 2))))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun K : ℝ => (2 : ℝ) ^ (-(K / 2))) Filter.atTop (nhds 0) := by
      have hb : Filter.Tendsto (fun K : ℝ => -(K / 2)) Filter.atTop Filter.atBot :=
        Filter.tendsto_neg_atTop_atBot.comp (Filter.tendsto_id.atTop_div_const (by norm_num))
      exact (tendsto_rpow_atBot_of_base_gt_one 2 (by norm_num)).comp hb
    have h2 : Filter.Tendsto (fun K : ℝ => 4 * Real.exp (-(K ^ 2 / (16 * L ^ 2)))) Filter.atTop (nhds 0) := by
      have hb : Filter.Tendsto (fun K : ℝ => -(K ^ 2 / (16 * L ^ 2))) Filter.atTop Filter.atBot :=
        Filter.tendsto_neg_atTop_atBot.comp ((Filter.tendsto_pow_atTop (by norm_num)).atTop_div_const
          (by positivity))
      have := (Real.tendsto_exp_atBot.comp hb).const_mul 4
      simpa using this
    simpa using h1.add h2
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hκ))
  set K := max K₀ 1 with hKdef
  have hK : (2 : ℝ) ^ (-(K / 2)) + 4 * Real.exp (-(K ^ 2 / (16 * L ^ 2))) < κ := hK₀ K (le_max_left _ _)
  have hKpos : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
  have part1 : ∀ (n : ℕ) (C : Finset (Fin n → Fin 2)), 2 ≤ C.card →
      BeatingGV42.MinDistAtLeast C (δ * n) → rate C ≤ holevoUniform σ + K / Real.sqrt n := by
    intro n C hC hmd
    by_contra hcon
    push Not at hcon
    have hn : 1 ≤ n := by
      by_contra h
      push Not at h
      have h0 : n = 0 := by omega
      subst h0
      have : C.card ≤ 1 := by
        calc C.card ≤ Fintype.card (Fin 0 → Fin 2) := Finset.card_le_univ C
          _ = 1 := by simp
      omega
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hsq1 : 1 ≤ Real.sqrt n := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hnR
    have hsqpos : 0 < Real.sqrt n := by linarith
    set Δ := rate C - holevoUniform σ with hΔdef
    have hΔ : K / Real.sqrt n < Δ := by rw [hΔdef]; linarith
    have hΔpos : 0 < Δ := lt_trans (div_pos hKpos hsqpos) hΔ
    obtain ⟨D, hDpsd, hDsum, hDsucc⟩ := hdec n C hC
    have hup := h7 Δ hΔpos n C hC le_rfl D hDpsd hDsum
    have hlow := hκC n C hC hmd
    have hKΔ : K < Real.sqrt n * Δ := by
      rw [div_lt_iff₀ hsqpos] at hΔ; linarith
    have hnΔ : K ≤ (n : ℝ) * Δ := by
      have hsn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by positivity)
      have hsn' : Real.sqrt n ≤ n := by nlinarith
      have : Real.sqrt n * Δ ≤ (n : ℝ) * Δ := mul_le_mul_of_nonneg_right hsn' hΔpos.le
      linarith
    have hb1 : (2 : ℝ) ^ (-((n : ℝ) * Δ / 2)) ≤ (2 : ℝ) ^ (-(K / 2)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      linarith
    have hb2 : Real.exp (-(Δ ^ 2 * n / (16 * L ^ 2))) ≤ Real.exp (-(K ^ 2 / (16 * L ^ 2))) := by
      apply Real.exp_le_exp.mpr
      apply neg_le_neg
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h1 : K ^ 2 < (Real.sqrt n * Δ) ^ 2 := by
        apply pow_lt_pow_left₀ hKΔ hKpos.le (by norm_num)
      have h2 : (Real.sqrt n * Δ) ^ 2 = Δ ^ 2 * n := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      linarith
    linarith
  refine ⟨⟨K, part1⟩, ?_⟩
  -- the asymptotic rate function
  have hterm : ∀ n : ℕ, 1 ≤ n →
      Real.logb 2 (A2 n ⌈δ * n⌉₊) / n ≤ holevoUniform σ + K / Real.sqrt n := by
    intro n hn
    set S : Finset (Finset (Fin n → Fin 2)) :=
      (Finset.univ : Finset (Finset (Fin n → Fin 2))).filter
        (fun C => BeatingGV42.MinDistAtLeast C ((⌈δ * n⌉₊ : ℕ) : ℝ)) with hSdef
    have hne : S.Nonempty := ⟨∅, by
      rw [hSdef, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, fun x hx => absurd hx (Finset.notMem_empty x)⟩⟩
    obtain ⟨C, hCS, hCeq⟩ := Finset.exists_mem_eq_sup S hne Finset.card
    have hA : A2 n ⌈δ * n⌉₊ = C.card := by
      unfold A2; rw [← hSdef]; exact hCeq
    have hCmd := (Finset.mem_filter.mp hCS).2
    -- a two-word code is admissible
    have h2 : 2 ≤ C.card := by
      set w0 : Fin n → Fin 2 := fun _ => 0
      set w1 : Fin n → Fin 2 := fun _ => 1
      have hw : w0 ≠ w1 := by
        intro h
        have := congrFun h ⟨0, by omega⟩
        simp [w0, w1] at this
      have hmem : ({w0, w1} : Finset (Fin n → Fin 2)) ∈ S := by
        rw [hSdef, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        intro x hx y hy hxy
        have hdist : hammingDist x y = n := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact absurd rfl hxy
          · simp [hammingDist, w0, w1]
          · simp [hammingDist, w0, w1]
          · exact absurd rfl hxy
        rw [hdist]
        have : ⌈δ * n⌉₊ ≤ n := by
          apply Nat.ceil_le.mpr
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          nlinarith
        exact_mod_cast this
      have := Finset.le_sup (f := Finset.card) hmem
      rw [hCeq] at this
      rw [Finset.card_pair hw] at this
      exact this
    have hCmd' : BeatingGV42.MinDistAtLeast C (δ * n) := by
      intro x hx y hy hxy
      exact le_trans (Nat.le_ceil _) (hCmd x hx y hy hxy)
    have := part1 n C h2 hCmd'
    rw [hA]
    exact this
  have hnonneg : ∀ n : ℕ, 0 ≤ Real.logb 2 (A2 n ⌈δ * n⌉₊) / n := by
    intro n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · apply div_nonneg _ (Nat.cast_nonneg _)
      apply Real.logb_nonneg (by norm_num)
      have := hterm n h
      -- A2 ≥ 1 since the empty code is admissible and some code has two words
      have hA1 : 1 ≤ A2 n ⌈δ * n⌉₊ := by
        unfold A2
        set w0 : Fin n → Fin 2 := fun _ => 0
        have hmem : ({w0} : Finset (Fin n → Fin 2)) ∈ (Finset.univ : Finset (Finset (Fin n → Fin 2))).filter
            (fun C => BeatingGV42.MinDistAtLeast C ((⌈δ * n⌉₊ : ℕ) : ℝ)) := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          intro x hx y hy hxy
          simp only [Finset.mem_singleton] at hx hy
          exact absurd (hx.trans hy.symm) hxy
        have := Finset.le_sup (f := Finset.card) hmem
        simpa using this
      exact_mod_cast hA1
  apply le_of_forall_pos_le_add
  intro ε hε
  apply Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_le Filter.atTop hnonneg)
  rw [Filter.eventually_atTop]
  refine ⟨⌈(K / ε) ^ 2⌉₊ + 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hnR : (K / ε) ^ 2 < n := by
    have h1 : (K / ε) ^ 2 ≤ ⌈(K / ε) ^ 2⌉₊ := Nat.le_ceil _
    have h2 : ((⌈(K / ε) ^ 2⌉₊ : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hn
    linarith
  have hsq : K / ε < Real.sqrt n := by
    rw [Real.lt_sqrt (by positivity)]; exact hnR
  have hsqpos : 0 < Real.sqrt n := lt_of_le_of_lt (by positivity) hsq
  have hKε : K / Real.sqrt n ≤ ε := by
    rw [div_le_iff₀ hsqpos]
    rw [div_lt_iff₀ hε] at hsq
    linarith
  linarith [hterm n hn1]
