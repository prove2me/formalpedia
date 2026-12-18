-- Prove2me | solution 1 for IntersubjGPT.proposition_S_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:58:34.863527+00:00
-- url     : https://prove2.me/submissions/714975b2-442f-42a5-b696-c3967a0d78cf

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_3e.hex_1b.Def_IntersubjGPT_Quantum

open IntersubjGPT
open scoped InnerProductSpace

private lemma s5_P0 (m : Fin 3 → ℝ) (z : Qubit) :
    (pauliDot m z) 0 = (m 2 : ℂ) * z 0 + ((m 0 : ℂ) - Complex.I * (m 1 : ℂ)) * z 1 := by
  simp [pauliDot, pauli, pauliMatrix, Fin.sum_univ_three, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]
  ring

private lemma s5_P1 (m : Fin 3 → ℝ) (z : Qubit) :
    (pauliDot m z) 1 = ((m 0 : ℂ) + Complex.I * (m 1 : ℂ)) * z 0 - (m 2 : ℂ) * z 1 := by
  simp [pauliDot, pauli, pauliMatrix, Fin.sum_univ_three, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]
  ring

private lemma s5_ext (T U : Qubit →L[ℂ] Qubit) (h0 : ∀ z, (T z) 0 = (U z) 0) (h1 : ∀ z, (T z) 1 = (U z) 1) :
    T = U := by
  refine ContinuousLinearMap.ext fun z => ?_
  ext i; fin_cases i
  · exact h0 z
  · exact h1 z

private lemma s5_anticomm (m n : Fin 3 → ℝ) :
    pauliDot m * pauliDot n + pauliDot n * pauliDot m =
      ((2 * (m 0 * n 0 + m 1 * n 1 + m 2 * n 2) : ℝ) : ℂ) • 1 := by
  apply s5_ext
  · intro z
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.mul_apply, PiLp.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, PiLp.smul_apply, smul_eq_mul,
      s5_P0, s5_P1]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  · intro z
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.mul_apply, PiLp.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, PiLp.smul_apply, smul_eq_mul,
      s5_P0, s5_P1]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring

private lemma s5_sq (m : Fin 3 → ℝ) :
    pauliDot m * pauliDot m = ((m 0 * m 0 + m 1 * m 1 + m 2 * m 2 : ℝ) : ℂ) • 1 := by
  apply s5_ext
  · intro z
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, PiLp.smul_apply, smul_eq_mul, s5_P0, s5_P1]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  · intro z
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, PiLp.smul_apply, smul_eq_mul, s5_P0, s5_P1]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring

private lemma s5_sa (m : Fin 3 → ℝ) : IsSelfAdjoint (pauliDot m) := by
  have hmat : pauliDot m = Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)
      (∑ i, ((m i : ℝ) : ℂ) • pauliMatrix i) := by
    simp only [pauliDot, pauli, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
  rw [hmat, IsSelfAdjoint, ← map_star]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pauliMatrix, Fin.sum_univ_three, Matrix.star_apply]

section Gen
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A self-adjoint `M` with `M² = κ²` (`κ > 0`) satisfies `κ + M ≥ 0`. -/
private lemma s5_kappa_add_nonneg {M : H →L[ℂ] H} (hM : IsSelfAdjoint M) {κ : ℝ} (hκ : 0 < κ)
    (hMM : M * M = ((κ ^ 2 : ℝ) : ℂ) • 1) : 0 ≤ ((κ : ℝ) : ℂ) • (1 : H →L[ℂ] H) + M := by
  set T : H →L[ℂ] H := ((κ : ℝ) : ℂ) • (1 : H →L[ℂ] H) + M with hT
  have hk : IsSelfAdjoint ((κ : ℝ) : ℂ) := Complex.conj_ofReal κ
  have hTsa : IsSelfAdjoint T :=
    (hk.smul (IsSelfAdjoint.one (R := H →L[ℂ] H))).add hM
  have hTT : T * T = ((2 * κ : ℝ) : ℂ) • T := by
    simp only [hT, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul,
      hMM]
    push_cast
    module
  have hnn : 0 ≤ star T * T := star_mul_self_nonneg T
  rw [hTsa.star_eq, hTT] at hnn
  have : T = ((2 * κ)⁻¹ : ℝ) • (((2 * κ : ℝ) : ℂ) • T) := by
    rw [← Complex.coe_smul, smul_smul]
    push_cast
    rw [inv_mul_cancel₀ (by
      have : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
      exact mul_ne_zero two_ne_zero this), one_smul]
  rw [this]
  exact smul_nonneg (by positivity) hnn

/-- The key bound: an effect below two commuting effects `a₀, a₁` with `a₀ + a₁ = 1` and
`a₀ a₁ = κ` has quadratic form at most `2κ ‖ψ‖²`. -/
private lemma s5_K3 {a₀ a₁ c : H →L[ℂ] H} (h0 : IsSelfAdjoint a₀) (h1 : IsSelfAdjoint a₁)
    (hsum : a₀ + a₁ = 1) (κ : ℝ) (h01 : a₀ * a₁ = ((κ : ℝ) : ℂ) • 1)
    (h10 : a₁ * a₀ = ((κ : ℝ) : ℂ) • 1) (hc : 0 ≤ c) (hc0 : c ≤ a₀) (hc1 : c ≤ a₁) (ψ : H) :
    RCLike.re ⟪c ψ, ψ⟫_ℂ ≤ 2 * κ * ‖ψ‖ ^ 2 := by
  have hcp := (ContinuousLinearMap.nonneg_iff_isPositive c).mp hc
  have hc0p := (ContinuousLinearMap.le_def c a₀).mp hc0
  have hc1p := (ContinuousLinearMap.le_def c a₁).mp hc1
  set u := a₁ ψ
  set v := a₀ ψ
  have hψ : ψ = u + v := by
    simp only [u, v]
    rw [← ContinuousLinearMap.add_apply, add_comm, hsum, ContinuousLinearMap.one_apply]
  -- parallelogram
  have hpar : RCLike.re ⟪c (u + v), u + v⟫_ℂ + RCLike.re ⟪c (u - v), u - v⟫_ℂ =
      2 * RCLike.re ⟪c u, u⟫_ℂ + 2 * RCLike.re ⟪c v, v⟫_ℂ := by
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      map_add, map_sub]
    ring
  have hneg : 0 ≤ RCLike.re ⟪c (u - v), u - v⟫_ℂ := hcp.re_inner_nonneg_left _
  have hu : RCLike.re ⟪c u, u⟫_ℂ ≤ RCLike.re ⟪a₀ u, u⟫_ℂ := by
    have := hc0p.re_inner_nonneg_left u
    simp only [ContinuousLinearMap.sub_apply, inner_sub_left, map_sub] at this
    linarith
  have hv : RCLike.re ⟪c v, v⟫_ℂ ≤ RCLike.re ⟪a₁ v, v⟫_ℂ := by
    have := hc1p.re_inner_nonneg_left v
    simp only [ContinuousLinearMap.sub_apply, inner_sub_left, map_sub] at this
    linarith
  have hu' : RCLike.re ⟪a₀ u, u⟫_ℂ = κ * RCLike.re ⟪a₁ ψ, ψ⟫_ℂ := by
    have e : ⟪a₀ u, u⟫_ℂ = ⟪a₁ (a₀ u), ψ⟫_ℂ := (h1.isSymmetric (a₀ u) ψ).symm
    rw [e]
    have e2 : a₁ (a₀ u) = ((κ : ℝ) : ℂ) • a₁ ψ := by
      simp only [u]
      rw [← ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply, h10,
        ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply]
    rw [e2, inner_smul_left]
    simp
  have hv' : RCLike.re ⟪a₁ v, v⟫_ℂ = κ * RCLike.re ⟪a₀ ψ, ψ⟫_ℂ := by
    have e : ⟪a₁ v, v⟫_ℂ = ⟪a₀ (a₁ v), ψ⟫_ℂ := (h0.isSymmetric (a₁ v) ψ).symm
    rw [e]
    have e2 : a₀ (a₁ v) = ((κ : ℝ) : ℂ) • a₀ ψ := by
      simp only [v]
      rw [← ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply, h01,
        ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply]
    rw [e2, inner_smul_left]
    simp
  have htot : RCLike.re ⟪a₁ ψ, ψ⟫_ℂ + RCLike.re ⟪a₀ ψ, ψ⟫_ℂ = ‖ψ‖ ^ 2 := by
    rw [← map_add, ← inner_add_left, ← ContinuousLinearMap.add_apply, add_comm, hsum,
      ContinuousLinearMap.one_apply, inner_self_eq_norm_sq]
  have hk : κ * RCLike.re ⟪a₁ ψ, ψ⟫_ℂ + κ * RCLike.re ⟪a₀ ψ, ψ⟫_ℂ = κ * ‖ψ‖ ^ 2 := by
    rw [← mul_add, htot]
  have hR : RCLike.re ⟪c ψ, ψ⟫_ℂ = RCLike.re ⟪c (u + v), u + v⟫_ℂ := by rw [← hψ]
  linarith

/-- Positivity from a quadratic-form bound. -/
private lemma s5_nonneg_of_forall {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    (h : ∀ ψ, 0 ≤ RCLike.re ⟪T ψ, ψ⟫_ℂ) : 0 ≤ T := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  exact ⟨hT.isSymmetric, fun ψ => h ψ⟩

end Gen


/-- A unit vector of `ℝ³` orthogonal to `λ`. -/
private lemma s5_exists_perp (lam : Fin 3 → ℝ) :
    ∃ n : Fin 3 → ℝ, n 0 * n 0 + n 1 * n 1 + n 2 * n 2 = 1 ∧
      lam 0 * n 0 + lam 1 * n 1 + lam 2 * n 2 = 0 := by
  by_cases h : lam 0 = 0 ∧ lam 1 = 0
  · refine ⟨![1, 0, 0], by simp, ?_⟩
    simp [h.1]
  · have hpos : 0 < lam 0 ^ 2 + lam 1 ^ 2 := by
      rcases not_and_or.mp h with h0 | h1
      · have := sq_pos_of_ne_zero h0; positivity
      · have := sq_pos_of_ne_zero h1; positivity
    set ρ := Real.sqrt (lam 0 ^ 2 + lam 1 ^ 2) with hρ
    have hρpos : 0 < ρ := Real.sqrt_pos.mpr hpos
    have hρρ : ρ * ρ = lam 0 ^ 2 + lam 1 ^ 2 := Real.mul_self_sqrt hpos.le
    refine ⟨![lam 1 / ρ, -lam 0 / ρ, 0], ?_, ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
        Matrix.tail_cons, mul_zero, add_zero]
      field_simp
      nlinarith [hρρ]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
        Matrix.tail_cons, mul_zero, add_zero]
      field_simp
      ring


/-- The whole argument for an abstract operator `P` with `P = P*`, `P² = r²`, together with an
anticommuting symmetry `Q`. -/
private lemma s5_main {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : H →L[ℂ] H) (hPsa : IsSelfAdjoint P) (r2 : ℝ) (hr0 : 0 ≤ r2) (hlam : r2 ≤ 1)
    (hPP : P * P = ((r2 : ℝ) : ℂ) • 1) (Q : H →L[ℂ] H) (hQsa : IsSelfAdjoint Q)
    (hQQ : Q * Q = 1) (hPQ : P * Q + Q * P = 0) (φ₀ : H) (hφ₀ : (1 + Q) φ₀ ≠ 0) (α : ℝ) :
    (IsAlphaIntersubjective (qEffects H) 1 α
        ![((1 / 2 : ℝ) : ℂ) • (1 + P), ((1 / 2 : ℝ) : ℂ) • (1 - P)] ↔ α ≤ r2) ∧
      (IsCompletelyAlphaIntersubjective (qEffects H) 1 α
        ![((1 / 2 : ℝ) : ℂ) • (1 + P), ((1 / 2 : ℝ) : ℂ) • (1 - P)] ↔ α ≤ r2) := by
  classical
  set h2c : ℂ := ((1 / 2 : ℝ) : ℂ) with hh2c
  set a₀ : H →L[ℂ] H := h2c • (1 + P) with ha₀
  set a₁ : H →L[ℂ] H := h2c • (1 - P) with ha₁
  set A : Fin 2 → H →L[ℂ] H := ![a₀, a₁] with hAdef
  have hhsa : IsSelfAdjoint h2c := Complex.conj_ofReal _
  have h1P : IsSelfAdjoint (1 + P) := (IsSelfAdjoint.one (R := H →L[ℂ] H)).add hPsa
  have h1mP : IsSelfAdjoint (1 - P) := (IsSelfAdjoint.one (R := H →L[ℂ] H)).sub hPsa
  have ha0sa : IsSelfAdjoint a₀ := hhsa.smul h1P
  have ha1sa : IsSelfAdjoint a₁ := hhsa.smul h1mP
  have hsum01 : a₀ + a₁ = 1 := by
    simp only [ha₀, ha₁, hh2c, ← smul_add]
    rw [show (1 + P + (1 - P) : H →L[ℂ] H) = (2 : ℂ) • 1 by rw [two_smul]; abel, smul_smul]
    push_cast
    norm_num
  have h01 : a₀ * a₁ = ((((1 - r2) / 4 : ℝ)) : ℂ) • 1 := by
    simp only [ha₀, ha₁, hh2c, smul_mul_smul_comm, add_mul, mul_sub, one_mul, mul_one, hPP]
    push_cast
    module
  have h10 : a₁ * a₀ = ((((1 - r2) / 4 : ℝ)) : ℂ) • 1 := by
    simp only [ha₀, ha₁, hh2c, smul_mul_smul_comm, sub_mul, mul_add, one_mul, mul_one, hPP]
    push_cast
    module
  have h01op : (0 : H →L[ℂ] H) ≤ 1 := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive]; exact ContinuousLinearMap.isPositive_one
  have ha0pos : 0 ≤ a₀ := by
    have e : a₀ = ((1 / 4 : ℝ) : ℂ) • (star (1 + P) * (1 + P)) +
        ((((1 - r2) / 4 : ℝ)) : ℂ) • 1 := by
      rw [h1P.star_eq]
      simp only [ha₀, hh2c, add_mul, mul_add, one_mul, mul_one, hPP]
      push_cast
      module
    rw [e]
    refine add_nonneg ?_ ?_
    · rw [Complex.coe_smul]; exact smul_nonneg (by norm_num) (star_mul_self_nonneg _)
    · rw [Complex.coe_smul]; exact smul_nonneg (by linarith) h01op
  have ha1pos : 0 ≤ a₁ := by
    have e : a₁ = ((1 / 4 : ℝ) : ℂ) • (star (1 - P) * (1 - P)) +
        ((((1 - r2) / 4 : ℝ)) : ℂ) • 1 := by
      rw [h1mP.star_eq]
      simp only [ha₁, hh2c, sub_mul, mul_sub, one_mul, mul_one, hPP]
      push_cast
      module
    rw [e]
    refine add_nonneg ?_ ?_
    · rw [Complex.coe_smul]; exact smul_nonneg (by norm_num) (star_mul_self_nonneg _)
    · rw [Complex.coe_smul]; exact smul_nonneg (by linarith) h01op
  have ha0le : a₀ ≤ 1 := by rw [← hsum01]; exact le_add_of_nonneg_right ha1pos
  have ha1le : a₁ ≤ 1 := by rw [← hsum01]; exact le_add_of_nonneg_left ha0pos
  have hAmeas : A ∈ Meas (qEffects H) 1 (Fin 2) := by
    refine ⟨fun x => ?_, ?_⟩
    · fin_cases x
      · exact ⟨ha0pos, ha0le⟩
      · exact ⟨ha1pos, ha1le⟩
    · simp [A, hsum01]
  have hK : ∀ c : H →L[ℂ] H, 0 ≤ c → c ≤ a₀ → c ≤ a₁ → ∀ ψ,
      RCLike.re ⟪c ψ, ψ⟫_ℂ ≤ (1 - r2) / 2 * ‖ψ‖ ^ 2 := by
    intro c hc hc0 hc1 ψ
    have := s5_K3 ha0sa ha1sa hsum01 ((1 - r2) / 4) h01 h10 hc hc0 hc1 ψ
    linarith
  have hα' : IsSelfAdjoint ((α : ℝ) : ℂ) := Complex.conj_ofReal α
  have hαsa : IsSelfAdjoint (α • (1 : H →L[ℂ] H)) := by
    rw [← Complex.coe_smul]; exact hα'.smul (IsSelfAdjoint.one _)
  -- (⇐) for every coarse-graining
  have hCIS : α ≤ r2 → IsCompletelyAlphaIntersubjective (qEffects H) 1 α A := by
    intro hα Y _ _ B hB hcg D hD
    obtain ⟨π, hπ⟩ := hcg
    obtain ⟨⟨hDeff, hDsum⟩, hrow, hcol⟩ := hD
    have hBy : ∀ y, B y = (if π 0 = y then a₀ else 0) + (if π 1 = y then a₁ else 0) := by
      intro y
      rw [← hπ y, Finset.sum_filter, Fin.sum_univ_two]
      simp [A]
    have hD0 : ∀ q, 0 ≤ D q := fun q => (hDeff q).1
    have hle1 : ∀ y y', D (y, y') ≤ B y := by
      intro y y'
      rw [← hrow y]
      exact Finset.single_le_sum (f := fun y'' => D (y, y'')) (fun i _ => hD0 (y, i))
        (Finset.mem_univ y')
    have hle2 : ∀ y y', D (y, y') ≤ B y' := by
      intro y y'
      rw [← hcol y']
      exact Finset.single_le_sum (f := fun y'' => D (y'', y')) (fun i _ => hD0 (i, y'))
        (Finset.mem_univ y)
    have hzero : ∀ y y', (B y = 0 ∨ B y' = 0) → D (y, y') = 0 := by
      intro y y' h
      rcases h with h | h
      · exact le_antisymm (h ▸ hle1 y y') (hD0 _)
      · exact le_antisymm (h ▸ hle2 y y') (hD0 _)
    rw [← sub_nonneg]
    by_cases hy : π 0 = π 1
    · have hBo : ∀ y, y ≠ π 0 → B y = 0 := by
        intro y hy'
        rw [hBy, if_neg (Ne.symm hy'), if_neg (fun h => hy' (hy.trans h).symm), add_zero]
      have hdiag : ∀ y, D (y, y) = B y := by
        intro y
        rw [← hrow y, Finset.sum_eq_single y]
        · intro y' _ hy'
          by_cases hy0 : y = π 0
          · exact hzero y y' (Or.inr (hBo y' (fun h => hy' (h.trans hy0.symm))))
          · exact hzero y y' (Or.inl (hBo y hy0))
        · intro h; exact absurd (Finset.mem_univ y) h
      rw [Finset.sum_congr rfl fun y _ => hdiag y, hB.2]
      have : (1 : H →L[ℂ] H) - α • 1 = (1 - α) • 1 := by rw [sub_smul, one_smul]
      rw [this]
      exact smul_nonneg (by linarith) h01op
    · set y₀ := π 0 with hy₀
      set y₁ := π 1 with hy₁
      have hB0 : B y₀ = a₀ := by rw [hBy, if_pos rfl, if_neg (Ne.symm hy), add_zero]
      have hB1 : B y₁ = a₁ := by rw [hBy, if_neg hy, if_pos rfl, zero_add]
      have hBo : ∀ y, y ≠ y₀ → y ≠ y₁ → B y = 0 := by
        intro y h0 h1
        rw [hBy, if_neg (Ne.symm h0), if_neg (Ne.symm h1), add_zero]
      have hd0 : D (y₀, y₀) = a₀ - D (y₀, y₁) := by
        rw [← hB0, ← hrow y₀, Fintype.sum_eq_add y₀ y₁ hy]
        · abel
        · rintro y ⟨h0, h1⟩; exact hzero _ _ (Or.inr (hBo y h0 h1))
      have hd1 : D (y₁, y₁) = a₁ - D (y₁, y₀) := by
        rw [← hB1, ← hrow y₁, Fintype.sum_eq_add y₀ y₁ hy]
        · abel
        · rintro y ⟨h0, h1⟩; exact hzero _ _ (Or.inr (hBo y h0 h1))
      have hdiag : ∑ y, D (y, y) = 1 - D (y₀, y₁) - D (y₁, y₀) := by
        rw [Fintype.sum_eq_add y₀ y₁ hy, hd0, hd1]
        · rw [← hsum01]; abel
        · rintro y ⟨h0, h1⟩; exact hzero _ _ (Or.inl (hBo y h0 h1))
      rw [hdiag]
      have hc : 0 ≤ D (y₀, y₁) := hD0 _
      have hc' : 0 ≤ D (y₁, y₀) := hD0 _
      have hc0 : D (y₀, y₁) ≤ a₀ := hB0 ▸ hle1 y₀ y₁
      have hc1 : D (y₀, y₁) ≤ a₁ := hB1 ▸ hle2 y₀ y₁
      have hc'1 : D (y₁, y₀) ≤ a₁ := hB1 ▸ hle1 y₁ y₀
      have hc'0 : D (y₁, y₀) ≤ a₀ := hB0 ▸ hle2 y₁ y₀
      have hcsa : IsSelfAdjoint (D (y₀, y₁)) := IsSelfAdjoint.of_nonneg hc
      have hc'sa : IsSelfAdjoint (D (y₁, y₀)) := IsSelfAdjoint.of_nonneg hc'
      refine s5_nonneg_of_forall
        ((((IsSelfAdjoint.one _).sub hcsa).sub hc'sa).sub hαsa) fun ψ => ?_
      have k1 := hK _ hc hc0 hc1 ψ
      have k2 := hK _ hc' hc'0 hc'1 ψ
      have e : RCLike.re ⟪(1 - D (y₀, y₁) - D (y₁, y₀) - α • (1 : H →L[ℂ] H)) ψ, ψ⟫_ℂ =
          ‖ψ‖ ^ 2 - RCLike.re ⟪D (y₀, y₁) ψ, ψ⟫_ℂ - RCLike.re ⟪D (y₁, y₀) ψ, ψ⟫_ℂ -
            α * ‖ψ‖ ^ 2 := by
        have hre : RCLike.re ⟪(α • (1 : H →L[ℂ] H)) ψ, ψ⟫_ℂ = α * ‖ψ‖ ^ 2 := by
          have : (α • (1 : H →L[ℂ] H)) ψ = ((α : ℂ)) • ψ := by
            rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, Complex.coe_smul]
          rw [this, inner_smul_left, Complex.conj_ofReal, ← inner_self_eq_norm_sq (𝕜 := ℂ) ψ]
          simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
        simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_left,
          map_sub, inner_self_eq_norm_sq] at hre ⊢
        rw [hre]
      rw [e]
      nlinarith [sq_nonneg ‖ψ‖]
  have hself : IsCompletelyAlphaIntersubjective (qEffects H) 1 α A →
      IsAlphaIntersubjective (qEffects H) 1 α A := by
    intro h
    refine h (Fin 2) A hAmeas ⟨id, fun y => ?_⟩
    simp [Finset.sum_filter]
  -- (⇒): an explicit self-joint measurement
  have hIS : IsAlphaIntersubjective (qEffects H) 1 α A → α ≤ r2 := by
    intro hα
    set Pr : H →L[ℂ] H := h2c • (1 + Q) with hPr
    have h1Q : IsSelfAdjoint (1 + Q) := (IsSelfAdjoint.one (R := H →L[ℂ] H)).add hQsa
    have hPrsa : IsSelfAdjoint Pr := hhsa.smul h1Q
    have hPrPr : Pr * Pr = Pr := by
      simp only [hPr, hh2c, smul_mul_smul_comm, add_mul, mul_add, one_mul, mul_one, hQQ]
      push_cast
      module
    have hPrpos : 0 ≤ Pr := by
      have := star_mul_self_nonneg Pr
      rwa [hPrsa.star_eq, hPrPr] at this
    set c : H →L[ℂ] H := ((((1 - r2) / 2 : ℝ)) : ℂ) • Pr with hc
    have hcpos : 0 ≤ c := by
      rw [hc, Complex.coe_smul]; exact smul_nonneg (by linarith) hPrpos
    have hQP : Q * P = -(P * Q) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hPQ
    have hpos_of : ∀ s : ℝ, (s = 1 ∨ s = -1) →
        0 ≤ ((1 / 4 : ℝ) : ℂ) • ((((1 + r2) : ℝ) : ℂ) • (1 : H →L[ℂ] H) +
          (((2 * s : ℝ) : ℂ) • P - (((1 - r2) : ℝ) : ℂ) • Q)) := by
      intro s hs
      set M : H →L[ℂ] H := (((2 * s : ℝ) : ℂ) • P - (((1 - r2) : ℝ) : ℂ) • Q) with hM
      have hs1 : IsSelfAdjoint (((2 * s : ℝ) : ℂ)) := Complex.conj_ofReal _
      have hs2 : IsSelfAdjoint ((((1 - r2) : ℝ) : ℂ)) := Complex.conj_ofReal _
      have hMsa : IsSelfAdjoint M := (hs1.smul hPsa).sub (hs2.smul hQsa)
      have hMM : M * M = ((((1 + r2) ^ 2 : ℝ)) : ℂ) • 1 := by
        rcases hs with rfl | rfl
        · simp only [hM, sub_mul, mul_sub, smul_mul_smul_comm, hPP, hQQ, hQP]
          push_cast
          module
        · simp only [hM, sub_mul, mul_sub, smul_mul_smul_comm, hPP, hQQ, hQP]
          push_cast
          module
      have := s5_kappa_add_nonneg hMsa (by linarith : (0 : ℝ) < 1 + r2) hMM
      rw [Complex.coe_smul]
      exact smul_nonneg (by norm_num) this
    have ha0c : 0 ≤ a₀ - c := by
      have e : a₀ - c = ((1 / 4 : ℝ) : ℂ) • ((((1 + r2) : ℝ) : ℂ) • (1 : H →L[ℂ] H) +
          (((2 * 1 : ℝ) : ℂ) • P - (((1 - r2) : ℝ) : ℂ) • Q)) := by
        simp only [ha₀, hc, hPr, hh2c]
        push_cast
        module
      rw [e]; exact hpos_of 1 (Or.inl rfl)
    have ha1c : 0 ≤ a₁ - c := by
      have e : a₁ - c = ((1 / 4 : ℝ) : ℂ) • ((((1 + r2) : ℝ) : ℂ) • (1 : H →L[ℂ] H) +
          (((2 * (-1) : ℝ) : ℂ) • P - (((1 - r2) : ℝ) : ℂ) • Q)) := by
        simp only [ha₁, hc, hPr, hh2c]
        push_cast
        module
      rw [e]; exact hpos_of (-1) (Or.inr rfl)
    have hca0 : c ≤ a₀ := sub_nonneg.mp ha0c
    let D : Fin 2 × Fin 2 → H →L[ℂ] H := fun q =>
      if q.1 = q.2 then (if q.1 = 0 then a₀ - c else a₁ - c) else c
    have hD : D ∈ JM (qEffects H) 1 A A := by
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · rintro ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp only [D] <;> simp
        · exact ⟨ha0c, (sub_le_self _ hcpos).trans ha0le⟩
        · exact ⟨hcpos, hca0.trans ha0le⟩
        · exact ⟨hcpos, hca0.trans ha0le⟩
        · exact ⟨ha1c, (sub_le_self _ hcpos).trans ha1le⟩
      · rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [D]
        simp
        try exact hsum01
        try (rw [← hsum01]; abel)
      · intro x
        fin_cases x <;> simp [D, A, Fin.sum_univ_two]
      · intro y
        fin_cases y <;> simp [D, A, Fin.sum_univ_two]
    have h := hα D hD
    rw [Fin.sum_univ_two] at h
    simp only [D] at h
    simp only [Fin.isValue, if_true, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, if_false] at h
    set φ : H := Pr φ₀ with hφ
    have hφ0 : φ ≠ 0 := by
      rw [hφ, hPr, ContinuousLinearMap.smul_apply]
      refine smul_ne_zero ?_ hφ₀
      rw [hh2c]; norm_num
    have hPrφ : Pr φ = φ := by
      rw [hφ, ← ContinuousLinearMap.mul_apply, hPrPr]
    have hcφ : c φ = ((((1 - r2) / 2 : ℝ)) : ℂ) • φ := by
      rw [hc, ContinuousLinearMap.smul_apply, hPrφ]
    have hT := (ContinuousLinearMap.nonneg_iff_isPositive _).mp (sub_nonneg.mpr h)
    have hre := hT.re_inner_nonneg_left φ
    have hTφ : ((a₀ - c + (a₁ - c)) - α • (1 : H →L[ℂ] H)) φ = ((r2 - α : ℝ) : ℂ) • φ := by
      have e1 : (a₀ - c + (a₁ - c)) - α • (1 : H →L[ℂ] H) = (a₀ + a₁) - (2 : ℂ) • c - α • 1 := by
        rw [two_smul]; abel
      rw [e1, hsum01]
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
        ContinuousLinearMap.smul_apply, hcφ, smul_smul]
      rw [← Complex.coe_smul]
      push_cast
      module
    have key : RCLike.re ⟪((r2 - α : ℝ) : ℂ) • φ, φ⟫_ℂ = (r2 - α) * ‖φ‖ ^ 2 := by
      rw [inner_smul_left, Complex.conj_ofReal, ← inner_self_eq_norm_sq (𝕜 := ℂ) φ]
      simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
    rw [hTφ, key] at hre
    have hn : 0 < ‖φ‖ ^ 2 := by positivity
    nlinarith
  exact ⟨⟨hIS, fun h => hself (hCIS h)⟩, ⟨fun h => hIS (hself h), hCIS⟩⟩

theorem solution (lam : Fin 3 → ℝ) (hlam : ∑ i, lam i ^ 2 ≤ 1) (α : ℝ) :
    (IsAlphaIntersubjective (qEffects Qubit) 1 α (unbiasedTwoOutcome lam) ↔
        α ≤ ∑ i, lam i ^ 2) ∧
      (IsCompletelyAlphaIntersubjective (qEffects Qubit) 1 α (unbiasedTwoOutcome lam) ↔
        α ≤ ∑ i, lam i ^ 2) := by
  have hr2 : ∑ i, lam i ^ 2 = lam 0 * lam 0 + lam 1 * lam 1 + lam 2 * lam 2 := by
    rw [Fin.sum_univ_three]; ring
  have hr0 : 0 ≤ ∑ i, lam i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hPP : pauliDot lam * pauliDot lam = (((∑ i, lam i ^ 2 : ℝ)) : ℂ) • 1 := by
    rw [s5_sq, hr2]
  obtain ⟨n, hn1, hnl⟩ := s5_exists_perp lam
  have hQQ : pauliDot n * pauliDot n = 1 := by
    rw [s5_sq, hn1]; simp
  have hPQ : pauliDot lam * pauliDot n + pauliDot n * pauliDot lam = 0 := by
    rw [s5_anticomm, hnl]
    refine ContinuousLinearMap.ext fun z => ?_
    ext i
    simp
  -- a vector not killed by `1 + Q`
  have hk0 : ∀ z : Qubit, ((1 + pauliDot n) z) 0 = z 0 + (n 2 : ℂ) * z 0 +
      ((n 0 : ℂ) - Complex.I * (n 1 : ℂ)) * z 1 := by
    intro z
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply, PiLp.add_apply, s5_P0]
    ring
  have hk1 : ∀ z : Qubit, ((1 + pauliDot n) z) 1 = z 1 +
      (((n 0 : ℂ) + Complex.I * (n 1 : ℂ)) * z 0 - (n 2 : ℂ) * z 1) := by
    intro z
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply, PiLp.add_apply, s5_P1]
  obtain ⟨φ₀, hφ₀⟩ : ∃ φ₀ : Qubit, (1 + pauliDot n) φ₀ ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have h0 := congrArg (fun w : Qubit => w 0) (hcon ket0)
    have h1 := congrArg (fun w : Qubit => w 1) (hcon ket1)
    simp only [hk0, hk1] at h0 h1
    simp [ket0, ket1] at h0 h1
    have e0 : (1 : ℂ) + (n 2 : ℂ) = 0 := by simpa using h0
    have e1 : (1 : ℂ) - (n 2 : ℂ) = 0 := by linear_combination h1
    have : (2 : ℂ) = 0 := by linear_combination e0 + e1
    norm_num at this
  exact s5_main (pauliDot lam) (s5_sa lam) (∑ i, lam i ^ 2) hr0 hlam hPP (pauliDot n) (s5_sa n)
    hQQ hPQ φ₀ hφ₀ α
